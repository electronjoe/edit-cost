import Std

/-!
# How many behaviors must a one-bit edit distinguish?

A new mode must be enabled exactly when it is compatible on every supported
configuration. A world is either clean (`none`) or has a conflict on one
configuration (`some x`). No source reveals the world. A Boolean experiment
may depend on at most `s` configurations. An editor may adapt each experiment
to every previous answer. The cost counts experiments, not computation.

`budget_iff` gives the precise deterministic threshold.
`uniform_conflict_lower` also bounds the mean over hidden conflicts.
`mixture_bound` treats
finite random seeds with per-world error guarantees.
-/

namespace Behavior

/-- A length-indexed tuple of independent Boolean switches. -/
inductive Config : Nat → Type where
  | empty : Config 0
  | bit {k : Nat} (b : Bool) (tail : Config k) : Config (k+1)
  deriving DecidableEq

def configs : (k : Nat) → List (Config k)
  | 0 => [.empty]
  | k+1 => (configs k).map (.bit false) ++ (configs k).map (.bit true)

theorem config_count (k : Nat) : (configs k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [configs, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem config_complete {k : Nat} (x : Config k) : x ∈ configs k := by
  induction x with
  | empty => simp [configs]
  | bit b x ih => cases b <;> simp [configs, ih]

theorem config_unique (k : Nat) : (configs k).Nodup := by
  induction k with
  | zero => simp [configs]
  | succ k ih =>
    rw [configs, List.Nodup, List.pairwise_append]
    refine ⟨List.Pairwise.map _ (by simp) ih, List.Pairwise.map _ (by simp) ih, ?_⟩
    intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    simp

theorem length_of_cover {α : Type} [DecidableEq α] {xs ys : List α}
    (unique : xs.Nodup) (cover : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hx := cover x (by simp)
    obtain ⟨fresh, unique'⟩ := List.nodup_cons.mp unique
    have recBound := ih (ys := ys.erase x) unique' (by
      intro y hy
      have neq : y ≠ x := by rintro rfl; exact fresh hy
      exact (List.mem_erase_of_ne neq).mpr (cover y (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem hx] at recBound
    cases ys with
    | nil => simp at hx
    | cons => simp_all only [List.length_cons, Nat.add_sub_cancel]; omega

abbrev World (k : Nat) := Option (Config k)

variable {k s : Nat}

/-- Only worlds in the support can give a different answer from the clean case. -/
structure Probe (k s : Nat) where
  support : List (Config k)
  limited : support.length ≤ s
  reply : World k → Bool
  locality : ∀ x, x ∉ support → reply (some x) = reply none

inductive Editor (k s : Nat) where
  | finish (enable : Bool)
  | ask (p : Probe k s) (next : Bool → Editor k s)

def edit : Editor k s → World k → Bool
  | .finish b, _ => b
  | .ask p next, w => edit (next (p.reply w)) w

def cost : Editor k s → World k → Nat
  | .finish _, _ => 0
  | .ask p next, w => cost (next (p.reply w)) w + 1

def Correct (t : Editor k s) := ∀ w, edit t w = w.isNone

/-- All configurations covered along the clean execution, with repetitions. -/
def trace : Editor k s → List (Config k)
  | .finish _ => []
  | .ask p next => p.support ++ trace (next (p.reply none))

theorem trace_capacity (t : Editor k s) : (trace t).length ≤ cost t none * s := by
  induction t with
  | finish => simp [trace, cost]
  | ask p next ih =>
    rw [trace, List.length_append, cost, Nat.succ_mul]
    have cap := ih (p.reply none)
    have bound := p.limited
    omega

theorem indistinguishable (t : Editor k s) (x : Config k) (h : x ∉ trace t) :
    edit t (some x) = edit t none := by
  induction t with
  | finish => rfl
  | ask p next ih =>
    simp only [trace, List.mem_append, not_or] at h
    rw [edit, edit, p.locality x h.1]
    exact ih _ h.2

/-- The clean run alone forces the lower bound. -/
theorem clean_lower (t : Editor k s) (h : Correct t) : 2^k ≤ cost t none * s := by
  rw [← config_count]
  apply Nat.le_trans _ (trace_capacity t)
  apply length_of_cover (config_unique k)
  intro x _
  apply Decidable.byContradiction
  intro missed
  have := indistinguishable t x missed
  simp [h (some x), h none] at this

/-- A concrete experiment reporting whether the batch contains a conflict. -/
def batch (xs : List (Config k)) (small : xs.length ≤ s) : Probe k s where
  support := xs
  limited := small
  reply := fun w => match w with
    | none => false
    | some x => decide (x ∈ xs)
  locality := by intro x h; simp [h]

/-- Up to q successive batches, stopping as soon as a conflict is found. -/
def scan (s : Nat) : Nat → List (Config k) → Editor k s
  | 0, _ => .finish true
  | q+1, xs =>
    .ask (batch (xs.take s) (by rw [List.length_take]; exact Nat.min_le_left _ _)) fun hit =>
      if hit then .finish false else scan s q (xs.drop s)

theorem scan_budget (q : Nat) (xs : List (Config k)) (w : World k) :
    cost (scan s q xs) w ≤ q := by
  induction q generalizing xs with
  | zero => simp [scan, cost]
  | succ q ih =>
    rw [scan, cost]
    split
    · simp [cost]
    · exact Nat.succ_le_succ (ih _)

theorem scan_clean (q : Nat) (xs : List (Config k)) :
    edit (scan s q xs) none = true := by
  induction q generalizing xs with
  | zero => rfl
  | succ q ih => simp [scan, edit, batch, ih]

theorem scan_conflict (q : Nat) (xs : List (Config k)) (x : Config k)
    (enough : xs.length ≤ q * s) (mem : x ∈ xs) :
    edit (scan s q xs) (some x) = false := by
  induction q generalizing xs with
  | zero =>
    simp at enough
    simp [enough] at mem
  | succ q ih =>
    by_cases hit : x ∈ xs.take s
    · simp [scan, edit, batch, hit]
    · have later : x ∈ xs.drop s := by
        have : x ∈ xs.take s ++ xs.drop s := by simpa
        exact (List.mem_append.mp this).resolve_left hit
      rw [Nat.succ_mul] at enough
      have rest := ih (xs.drop s) (by rw [List.length_drop]; omega) later
      simp [scan, edit, batch, hit, rest]

/-- Exact threshold, including k = 0 and zero budget or zero support. -/
theorem budget_iff (k s q : Nat) :
    (∃ t : Editor k s, Correct t ∧ ∀ w, cost t w ≤ q) ↔ 2^k ≤ q * s := by
  constructor
  · rintro ⟨t, ht, hq⟩
    exact Nat.le_trans (clean_lower t ht) (Nat.mul_le_mul_right _ (hq none))
  · intro enough
    refine ⟨scan s q (configs k), ?_, scan_budget _ _⟩
    intro w
    cases w with
    | none => exact scan_clean _ _
    | some x =>
      exact scan_conflict _ _ _ (by rwa [config_count]) (config_complete x)

theorem one_at_a_time (k q : Nat) :
    (∃ t : Editor k 1, Correct t ∧ ∀ w, cost t w ≤ q) ↔ 2^k ≤ q := by
  simpa using budget_iff k 1 q


/-! ## Average over hidden conflicts

Even discarding the clean case from the cost distribution, an editor that
must handle it correctly needs many probes on average.
-/

def conflictCost (t : Editor k s) (xs : List (Config k)) : Nat :=
  (xs.map (fun x => cost t (some x))).sum

private def residual (p : Probe k s) (xs : List (Config k)) :=
  xs.filter (fun x => decide (x ∉ p.support))

private theorem remaining (p : Probe k s) (xs : List (Config k)) (unique : xs.Nodup) :
    xs.length ≤ (residual p xs).length + s := by
  let touched := fun x => decide (x ∈ p.support)
  have bound : (xs.filter touched).length ≤ p.support.length :=
    length_of_cover (unique.sublist List.filter_sublist)
      (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  have partition : xs.length = (residual p xs).length + (xs.filter touched).length := by
    clear bound unique
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x ∈ p.support <;>
        simp [touched, residual, hx] at ih ⊢ <;> omega
  exact Nat.le_trans (Nat.le_of_eq partition) (Nat.add_le_add_left (Nat.le_trans bound p.limited) _)

private theorem charge (p : Probe k s) (next : Bool → Editor k s) (xs : List (Config k)) :
    xs.length + conflictCost (next (p.reply none)) (residual p xs)
      ≤ conflictCost (.ask p next) xs := by
  induction xs with
  | nil => simp [residual, conflictCost]
  | cons x xs ih =>
    by_cases hx : x ∈ p.support
    · simp [residual, conflictCost, hx, cost] at ih ⊢
      omega
    · simp [residual, conflictCost, hx, cost, p.locality x hx] at ih ⊢
      omega

private theorem step_bound {n r s : Nat} (left : n ≤ r + s) :
    n * (n+s) ≤ r * (r+s) + 2*s*n := by
  have h := Nat.mul_le_mul_left (n+r) left
  simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm r n, Nat.mul_comm s n] at h ⊢
  omega

private theorem conflict_sum (t : Editor k s) (xs : List (Config k)) (unique : xs.Nodup)
    (clear : edit t none = true) (hit : ∀ x ∈ xs, edit t (some x) = false) :
    xs.length * (xs.length + s) ≤ 2*s * conflictCost t xs := by
  induction t generalizing xs with
  | finish b =>
    cases xs with
    | nil => simp
    | cons x xs =>
      have bad := hit x (by simp)
      have hb : b = true := clear
      simp [edit, hb] at bad
  | ask p next ih =>
    have recBound := ih (p.reply none) (residual p xs)
      (unique.sublist List.filter_sublist) clear (by
        intro x hx
        obtain ⟨hx, out⟩ := List.mem_filter.mp hx
        have bad := hit x hx
        rw [edit, p.locality x (of_decide_eq_true out)] at bad
        exact bad)
    have step := step_bound (remaining p xs unique)
    have bill := Nat.mul_le_mul_left (2*s) (charge p next xs)
    rw [Nat.mul_add] at bill
    omega

/-- Writing N = 2^k, the mean cost for a uniform single conflict is at least
(N+s)/(2s) for s positive. In particular, singleton tests cost (N+1)/2
on average or more, even without counting the clean execution. -/
theorem uniform_conflict_lower (t : Editor k s) (h : Correct t) :
    2^k * (2^k + s) ≤ 2*s * conflictCost t (configs k) := by
  have lower := conflict_sum t (configs k) (config_unique _) (h none) (fun x _ => h (some x))
  rwa [config_count] at lower

/-! ## Finite randomization

A list of trees represents uniform random seeds. Repeating trees models
arbitrary rational weights. We allow a different cost for every seed and
world and bound the *mean* cost on the clean world, without a query cap.
-/

def mistake (t : Editor k s) (w : World k) : Nat :=
  if edit t w = w.isNone then 0 else 1

def errors (ts : List (Editor k s)) (w : World k) : Nat :=
  (ts.map (fun t => mistake t w)).sum

def cleanCost (ts : List (Editor k s)) : Nat :=
  (ts.map (fun t => cost t none)).sum

private theorem count_covered (t : Editor k s) (h : edit t none = true)
    (xs : List (Config k)) :
    xs.length ≤ (xs.filter (fun x => decide (x ∈ trace t))).length +
      (xs.map (fun x => mistake t (some x))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases cov : x ∈ trace t
    · simp only [List.length_cons, List.filter_cons, decide_eq_true cov, ↓reduceIte,
        List.map_cons, List.sum_cons]
      omega
    · have bad : mistake t (some x) = 1 := by
        simp [mistake, indistinguishable t x cov, h]
      simp only [List.length_cons, List.filter_cons, decide_eq_false cov,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, bad]
      omega

private theorem cost_or_mistakes (t : Editor k s) :
    2^k ≤ cost t none * s + 2^k * mistake t none +
      ((configs k).map (fun x => mistake t (some x))).sum := by
  cases h : edit t none with
  | false =>
    have bad : mistake t none = 1 := by simp [mistake, h]
    rw [bad, Nat.mul_one]
    omega
  | true =>
    have h₁ := count_covered t h (configs k)
    rw [config_count] at h₁
    have h₂ : ((configs k).filter (fun x => decide (x ∈ trace t))).length ≤
        (trace t).length :=
      length_of_cover ((config_unique k).sublist List.filter_sublist)
        (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    have h₃ := trace_capacity t
    omega

private theorem sum_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (e : Nat)
    (h : ∀ x, f x ≤ e) : (xs.map f).sum ≤ xs.length * e := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h x
    omega

/-- Count all (seed, exceptional configuration) pairs. Each is either
covered by a probe, mistaken on the clean world or mistaken on the exception. -/
theorem pair_bound (ts : List (Editor k s)) :
    2^k * ts.length ≤ cleanCost ts * s + 2^k * errors ts none +
      ((configs k).map (fun x => errors ts (some x))).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have add_error (w : World k) : errors (t::ts) w = mistake t w + errors ts w := rfl
    have add_cost : cleanCost (t::ts) = cost t none + cleanCost ts := rfl
    simp only [List.length_cons, Nat.mul_succ, add_cost, Nat.add_mul, add_error, Nat.mul_add]
    rw [sum_add (configs k) (fun x => mistake t (some x)) (fun x => errors ts (some x))]
    have := cost_or_mistakes t
    omega

/-- With per-world error at most e/r for r seeds, mean clean cost times s
is at least 2^k * (1 - 2e/r). The inequality here clears all denominators. -/
theorem mixture_bound (ts : List (Editor k s)) (e : Nat)
    (he : ∀ w, errors ts w ≤ e) :
    2^k * (ts.length - 2*e) ≤ cleanCost ts * s := by
  have h₁ := pair_bound ts
  have h₂ := sum_bound (configs k) (fun x => errors ts (some x)) e
    (fun x => he (some x))
  rw [config_count] at h₂
  have h₃ := Nat.mul_le_mul_left (2^k) (he none)
  rw [Nat.mul_sub, Nat.two_mul, Nat.mul_add]
  omega

end Behavior
