import EditCost.Scaling.Growth
import EditCost.Foundations.Behavior

/-!
# From parent choices to the cost of a correct editor

Histories record every parent and boundary bit, even if the bit has no
effect on relevance. At each stage we sum over every old parent and both
bits exactly once. The number of choices depends only on the stage, so this
counts histories with the same weights as uniform independent choices.

The graph is revealed to the editor at no charge. In the behavioral model
each live node contributes one independent Boolean switch. For each history
the editor must work on the clean system and every single-conflict system.
-/
namespace Histories

inductive History : Nat → Type where
  | root : History 0
  | attach {n : Nat} (old : History n) (parent : Fin (n+1)) (pass : Bool) :
      History (n+1)

/-- The most recent node is index zero. Older nodes shift by one.
    A new node is live exactly when the edge passes relevance from a live parent. -/
def live : {n : Nat} → History n → Fin (n+1) → Bool
  | _, .root => fun _ => true
  | _, .attach old parent pass =>
    Fin.cases (live old parent && pass) (live old)

/-- Sum over all indices by splitting off zero and shifting the rest. -/
def overFin : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m+1, f => f 0 + overFin m (fun i => f i.succ)

def pop {m : Nat} (b : Fin m → Bool) := overFin m (fun i => (b i).toNat)

def count {n : Nat} (h : History n) := pop (live h)

theorem count_attach {n : Nat} (h : History n) (p : Fin (n+1)) (b : Bool) :
    count (.attach h p b) = count h + (live h p && b).toNat := by
  simp only [count, pop, overFin, live, Fin.cases_zero, Fin.cases_succ]
  exact Nat.add_comm _ _

theorem pop_le {m : Nat} (b : Fin m → Bool) : pop b ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    have lim := ih (fun i => b i.succ)
    change (b 0).toNat + pop (fun i => b i.succ) ≤ m+1
    cases b 0 <;> simp <;> omega

/-- Each false bit earns x. A true bit earns y for live parents, x otherwise. -/
theorem parent_sum {m : Nat} (b : Fin m → Bool) (x y : Nat) :
    overFin m (fun i => x + if b i then y else x) =
      (2*m-pop b) * x + pop b * y := by
  induction m with
  | zero => simp [overFin, pop]
  | succ m ih =>
    let tail := fun i : Fin m => b i.succ
    have decomp : pop b = (b 0).toNat + pop tail := rfl
    have lim := pop_le tail
    rw [overFin, ih tail, decomp]
    cases b 0 with
    | false =>
      have stays : 2*(m+1) - (0 + pop tail) = (2*m - pop tail) + 2 := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false]
      rw [stays, Nat.add_mul, Nat.two_mul x, Nat.zero_add]
      omega
    | true =>
      have stays : 2*(m+1) - (1 + pop tail) = (2*m - pop tail) + 1 := by omega
      simp only [↓reduceIte, Bool.toNat_true, stays, Nat.add_mul, Nat.one_mul]
      omega

/-- Sum directly over the labeled parent histories, without merging states. -/
def sum : (n : Nat) → (History n → Nat) → Nat
  | 0, f => f .root
  | n+1, f => sum n (fun h => overFin (n+1) (fun i =>
      f (.attach h i false) + f (.attach h i true)))

theorem transition {n : Nat} (h : History n) (f : Growth.Payoff) :
    overFin (n+1) (fun i =>
      f (count (.attach h i false)) + f (count (.attach h i true))) =
    Growth.next (n+1) f (count h) := by
  refine Eq.trans (b := overFin (n+1) (fun i => f (count h) +
    if live h i then f (count h + 1) else f (count h))) ?_ ?_
  · apply congrArg (overFin (n+1))
    funext i
    rw [count_attach, count_attach]
    cases live h i <;> simp
  · exact parent_sum (live h) _ _

/-- The scalar recurrence is exact for every payoff on the number of live nodes. -/
theorem sum_count (n : Nat) (f : Growth.Payoff) :
    sum n (fun h => f (count h)) = Growth.total n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sum, Growth.total, ← ih]
    apply congrArg (sum n)
    funext h
    exact transition h f

theorem size (n : Nat) : sum n (fun _ => 1) = Growth.mass n :=
  sum_count n (fun _ => 1)

theorem live_total (n : Nat) : sum n count = Growth.reads n :=
  sum_count n id

private theorem overFin_mono {m : Nat} {f g : Fin m → Nat}
    (le : ∀ i, f i ≤ g i) : overFin m f ≤ overFin m g := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    rw [overFin, overFin]
    exact Nat.add_le_add (le 0) (ih fun i => le i.succ)

theorem sum_mono {n : Nat} {f g : History n → Nat}
    (le : ∀ h, f h ≤ g h) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact le .root
  | succ n ih =>
    rw [sum, sum]
    apply ih
    intro h
    exact overFin_mono fun i =>
      Nat.add_le_add (le (.attach h i false)) (le (.attach h i true))

/-- A different adaptive editor may be chosen for every observed history. -/
abbrev Policy (n : Nat) := (h : History n) → Behavior.Editor (count h) 1

def Valid {n : Nat} (e : Policy n) := ∀ h, Behavior.Correct (e h)

def cleanTotal {n : Nat} (e : Policy n) :=
  sum n (fun h => Behavior.cost (e h) none)

theorem clean_lower {n : Nat} (e : Policy n) (correct : Valid e) :
    Growth.tests n ≤ cleanTotal e := by
  unfold Growth.tests cleanTotal
  rw [← sum_count]
  apply sum_mono
  intro h
  simpa using Behavior.clean_lower (e h) (correct h)

/-- A matching policy using an explicit scan on each history. -/
def exhaustive (n : Nat) : Policy n :=
  fun h => Behavior.scan 1 (2 ^ count h) (Behavior.configs (count h))

theorem exhaustive_valid (n : Nat) : Valid (exhaustive n) := by
  intro h w
  cases w with
  | none => exact Behavior.scan_clean _ _
  | some x =>
    exact Behavior.scan_conflict _ _ _ (by simp [Behavior.config_count])
      (Behavior.config_complete x)

theorem attainable (n : Nat) :
    cleanTotal (exhaustive n) = Growth.tests n := by
  apply Nat.le_antisymm _ (clean_lower _ (exhaustive_valid n))
  unfold Growth.tests cleanTotal
  rw [← sum_count]
  apply sum_mono
  intro h
  exact Behavior.scan_budget _ _ _

theorem exponential_cost {n : Nat} (e : Policy n) (correct : Valid e) :
    4^n * (2 * Growth.mass n) ≤ 3^n * cleanTotal e :=
  Nat.le_trans (Growth.exponential n).1 (Nat.mul_le_mul_left _ (clean_lower e correct))

end Histories
