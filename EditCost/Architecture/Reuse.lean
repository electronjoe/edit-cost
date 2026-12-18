import Std

/-!
# Rebuilding validated summaries across edits

A query about one interface has an unavoidable fee and an extra cost if the
evidence must be reconstructed from scratch. At any query we may instead pay
a fixed rebuild price B. A valid summary then covers all queries about that
interface until a dependency invalidates it. We do not assume the request
stream, fee or premium is predictable. These are natural-number costs.

This is a reduction to ski rental, with variable rentals known at the time
of service and a reset whenever previously validated evidence goes stale.
The cache is unbounded, costs add over interfaces, and summaries are correct
throughout their validity periods. The invalidation relation is given, not
inferred from static import edges.
-/

namespace Reuse

inductive Op where
  | reset
  | ask (fee premium : Nat)
  deriving Repr, DecidableEq

/-- True means rebuild. The first argument is cumulative premium paid since
the last reset. Giving the entire remaining stream to a comparator permits
clairvoyance. Any action sequence on a fixed trace can be encoded since
different decision times have different remaining lengths. -/
abbrev Plan := Nat → List Op → Bool

/-- Cost that cannot be saved by a cached summary. -/
def fees : List Op → Nat
  | [] => 0
  | .reset :: xs => fees xs
  | .ask f _ :: xs => f + fees xs

/-- Premium only. None means valid, some d means invalid with d previously
spent on reconstruction. Once rebuilt it is free to retain until reset. -/
def run (B : Nat) (p : Plan) : Option Nat → List Op → Nat
  | _, [] => 0
  | _, .reset :: xs => run B p (some 0) xs
  | none, .ask _ _ :: xs => run B p none xs
  | some d, .ask f r :: xs =>
    if p d (.ask f r :: xs) then B + run B p none xs
    else r + run B p (some (d+r)) xs

def cost (B : Nat) (p : Plan) (xs : List Op) : Nat :=
  fees xs + run B p (some 0) xs

/-- Premium of reconstructing each answer until the next reset. -/
def rent : List Op → Nat
  | [] | .reset :: _ => 0
  | .ask _ r :: xs => r + rent xs

/-- Premium actually paid through the first validity period. -/
def epoch (B : Nat) (p : Plan) (d : Nat) : List Op → Nat
  | [] | .reset :: _ => 0
  | .ask f r :: xs =>
    if p d (.ask f r :: xs) then B else r + epoch B p (d+r) xs

/-- The second term keeps exactly the costs after the first reset. -/
theorem split_epoch (B : Nat) (p : Plan) (d : Nat) (xs : List Op) :
    run B p (some d) xs = epoch B p d xs + run B p none xs := by
  induction xs generalizing d with
  | nil => simp [run, epoch]
  | cons x xs ih =>
    cases x with
    | reset => simp [run, epoch]
    | ask f r =>
      simp only [run, epoch]
      split
      · rfl
      · rw [ih, Nat.add_assoc]

/-- Clairvoyant choice. Buy at the first query if renting costs at least B. -/
def oracle (B : Nat) : Plan := fun _ xs => decide (B ≤ rent xs)

/-- Online choice. Never examines the tail of the stream. -/
def threshold (B : Nat) : Plan
  | d, .ask _ r :: _ => decide (B ≤ d+r)
  | _, _ => false

/-- No mixed strategy in an epoch beats the cheaper of rebuilding and
renting throughout, even with access to the whole future. -/
theorem epoch_lower (B : Nat) (p : Plan) (d : Nat) (xs : List Op) :
    min B (rent xs) ≤ epoch B p d xs := by
  induction xs generalizing d with
  | nil => simp [rent, epoch]
  | cons x xs ih =>
    cases x with
    | reset => simp [rent, epoch]
    | ask f r =>
      simp only [rent, epoch]
      have h := ih (d+r)
      split <;> omega

theorem oracle_epoch (B d : Nat) (xs : List Op) :
    epoch B (oracle B) d xs = min B (rent xs) := by
  induction xs generalizing d with
  | nil => simp [epoch, rent]
  | cons x xs ih =>
    cases x with
    | reset => simp [epoch, rent]
    | ask f r =>
      simp only [epoch, oracle, rent, decide_eq_true_eq]
      split
      · omega
      · rw [ih]
        omega

/-- A comparison on arbitrary single epochs extends to a whole trace. -/
theorem compose (B a b : Nat) (p q : Plan)
    (h : ∀ xs, a * epoch B p 0 xs ≤ b * epoch B q 0 xs) (xs : List Op) :
    a * run B p (some 0) xs ≤ b * run B q (some 0) xs := by
  have later : a * run B p none xs ≤ b * run B q none xs := by
    induction xs with
    | nil => simp [run]
    | cons x xs ih =>
      cases x with
      | ask => exact ih
      | reset =>
        simp only [run, split_epoch, Nat.mul_add]
        exact Nat.add_le_add (h xs) ih
  rw [split_epoch, split_epoch, Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add (h xs) later

theorem oracle_optimal (B : Nat) (q : Plan) (xs : List Op) :
    cost B (oracle B) xs ≤ cost B q xs := by
  have h := compose B 1 1 (oracle B) q (fun ys => by
    simp only [Nat.one_mul, oracle_epoch]
    exact epoch_lower B q 0 ys) xs
  simp only [Nat.one_mul] at h
  exact Nat.add_le_add_left h _

/-- No wasted investment on an epoch whose premium stays below B. -/
theorem short_epoch (B d : Nat) (xs : List Op) (h : d + rent xs < B) :
    epoch B (threshold B) d xs = rent xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | reset => rfl
    | ask f r =>
      simp only [rent] at h
      simp only [epoch, threshold, rent, decide_eq_true_eq]
      split
      · omega
      · rw [ih (d+r) (by omega)]

/-- A threshold-crossing purchase spends at most (B−1) previous rentals
plus B for the rebuild, regardless of the size of the crossing premium. -/
theorem epoch_cap (B d : Nat) (xs : List Op) (h : d < B) :
    d + epoch B (threshold B) d xs ≤ 2*B-1 := by
  induction xs generalizing d with
  | nil => simp only [epoch]; omega
  | cons x xs ih =>
    cases x with
    | reset => simp only [epoch]; omega
    | ask f r =>
      simp only [epoch, threshold, decide_eq_true_eq]
      split
      · omega
      · rw [← Nat.add_assoc]
        exact ih (d+r) (by omega)

/-- Sharp discrete deterministic premium bound, against any comparator. -/
theorem premium_ratio (B : Nat) (q : Plan) (xs : List Op) :
    B * run B (threshold B) (some 0) xs ≤ (2*B-1) * run B q (some 0) xs := by
  apply compose
  intro ys
  have h := epoch_lower B q 0 ys
  by_cases small : rent ys < B
  · rw [short_epoch B 0 ys (by omega)]
    exact Nat.mul_le_mul (by omega) (by omega)
  · by_cases pos : 0 < B
    · have cap := epoch_cap B 0 ys pos
      rw [Nat.mul_comm B]
      exact Nat.mul_le_mul (by omega) (by omega)
    · have hz : B = 0 := by omega
      simp [hz]

/-- The ratio carries over to the total cost, including the access fees. -/
theorem threshold_ratio (B : Nat) (q : Plan) (xs : List Op) :
    B * cost B (threshold B) xs ≤ (2*B-1) * cost B q xs := by
  unfold cost
  rw [Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (premium_ratio B q xs)

theorem threshold_bound (B : Nat) (q : Plan) (xs : List Op) :
    cost B (threshold B) xs + fees xs ≤ 2 * cost B q xs := by
  have comp := compose B 1 2 (threshold B) q (fun ys => by
    have h := epoch_lower B q 0 ys
    by_cases small : rent ys < B
    · rw [short_epoch B 0 ys (by omega)]
      omega
    · by_cases pos : 0 < B
      · have cap := epoch_cap B 0 ys pos
        omega
      · have hz : B = 0 := by omega
        subst B
        cases ys with
        | nil => simp [epoch]
        | cons x ys => cases x <;> simp [epoch, threshold]) xs
  unfold cost
  omega


section Sharpness

/-- Identical unit premiums, no resets and no unavoidable fees. -/
def units (n : Nat) : List Op := List.replicate n (.ask 0 1)

theorem units_succ (n : Nat) : units (n+1) = .ask 0 1 :: units n :=
  List.replicate_succ

theorem rent_units (n : Nat) : rent (units n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [units_succ, rent, ih, Nat.add_comm]

theorem cost_units (B n : Nat) (p : Plan) :
    cost B p (units n) = epoch B p 0 (units n) := by
  have h : fees (units n) = 0 ∧ run B p none (units n) = 0 := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih => simp only [units_succ, fees, run, Nat.zero_add]; exact ih
  rw [cost, split_epoch, h.1, h.2, Nat.zero_add, Nat.add_zero]

/-- On the unit traces a deterministic online rule cannot know the horizon
at the time of a decision. While uncached the prefix is determined by d. -/
def HorizonBlind (p : Plan) : Prop :=
  ∀ d n, p d (units (n+1)) = p d (units 1)

theorem threshold_blind (B : Nat) : HorizonBlind (threshold B) := by
  intro d n
  rw [units_succ]
  rfl

private theorem first_buy (p : Plan) (k : Nat) :
    (∀ i, i < k → p i (units 1) = false) ∨
    ∃ t < k, p t (units 1) = true ∧ ∀ i, i < t → p i (units 1) = false := by
  induction k with
  | zero => left; intro i h; omega
  | succ k ih =>
    rcases ih with all | ⟨t, ht, buy, prev⟩
    · cases hc : p k (units 1) with
      | true => right; exact ⟨k, by omega, hc, all⟩
      | false =>
        left
        intro i hi
        by_cases h : i = k
        · exact h ▸ hc
        · exact all i (by omega)
    · right; exact ⟨t, by omega, buy, prev⟩

private theorem skip_rentals (p : Plan) (hp : HorizonBlind p) (B k n : Nat)
    (h : ∀ i, i < k → p i (units 1) = false) :
    epoch B p 0 (units (k+n)) = k + epoch B p k (units n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [show k+1+n = k+(n+1) by omega,
      ih (n+1) (fun i hi => h i (by omega))]
    have step : p k (.ask 0 1 :: units n) = false := by
      rw [← units_succ, hp, h k (by omega)]
    rw [units_succ, epoch, step]
    simp [Nat.add_assoc]

/-- For any deterministic online policy and positive price, a stream of at
most 2B−1 identical requests forces ratio at least 2−1/B, with nonzero
offline cost. The lower bound holds even in the one-summary special case. -/
theorem unavoidable (B : Nat) (hB : 0 < B) (p : Plan) (hp : HorizonBlind p) :
    ∃ n, 0 < n ∧ n ≤ 2*B-1 ∧ 0 < cost B (oracle B) (units n) ∧
      (2*B-1) * cost B (oracle B) (units n) ≤ B * cost B p (units n) := by
  rcases first_buy p (B-1) with all | ⟨t, ht, buy, prev⟩
  · refine ⟨B-1+B, by omega, by omega, ?_, ?_⟩
    · rw [cost_units, oracle_epoch, rent_units]; omega
    · rw [cost_units, oracle_epoch, rent_units, cost_units, skip_rentals p hp B _ _ all]
      have h := epoch_lower B p (B-1) (units B)
      rw [rent_units] at h
      rw [Nat.mul_comm (2*B-1)]
      exact Nat.mul_le_mul (by omega) (by omega)
  · refine ⟨t+1, by omega, by omega, ?_, ?_⟩
    · rw [cost_units, oracle_epoch, rent_units]; omega
    · rw [cost_units, oracle_epoch, rent_units, cost_units, skip_rentals p hp B _ _ prev,
        Nat.min_eq_right (by omega)]
      have hit : epoch B p t (units 1) = B := by
        change epoch B p t [.ask 0 1] = B
        change p t [.ask 0 1] = true at buy
        rw [epoch, buy]
        rfl
      rw [hit, show 2*B-1 = B + (B-1) by omega, Nat.add_mul]
      calc
        _ ≤ B * (t+1) + (B-1) * B := Nat.add_le_add_left
          (Nat.mul_le_mul_left (B-1) (by omega)) _
        _ = B * (t+B) := by
          rw [Nat.mul_comm (B-1), ← Nat.mul_add, show t+1+(B-1) = t+B by omega]

/-- Rebuilding immediately without checking break-even can lose a factor
of B on a single request. -/
theorem premature_rebuild (B : Nat) (hB : 0 < B) :
    cost B (fun _ _ => true) (units 1) = B ∧ cost B (oracle B) (units 1) = 1 := by
  constructor
  · rw [cost_units]; rfl
  · rw [cost_units, oracle_epoch, rent_units]; omega

end Sharpness

section Repository

/-- A summary depends on a set of semantic facts. These edges may vary
across edits. Record the facts changed or invalidated before serving the
current edit's requests. Each request specifies (fee, miss premium).
The caller can provide a transitive dependency relation here. -/
structure Project (S V A : Type) where
  price : S → Nat
  depends : A → S → V → Bool
  changed : A → List V
  request : A → S → Option (Nat × Nat)

variable {S V A : Type}

def trace (g : Project S V A) (key : S) (edits : List A) : List Op :=
  edits.flatMap fun a =>
    (if (g.changed a).any (g.depends a key) then [.reset] else []) ++
    match g.request a key with
    | some (f,r) => [.ask f r]
    | none => []

/-- Sum costs for independently maintainable summaries. Supply each key
once for an ordinary graph. Repetitions act as multiplicities. -/
def bill (g : Project S V A) (keys : List S) (edits : List A) (p : S → Plan) : Nat :=
  (keys.map fun s => cost (g.price s) (p s) (trace g s edits)).sum

def fixedFees (g : Project S V A) (keys : List S) (edits : List A) : Nat :=
  (keys.map fun s => fees (trace g s edits)).sum

theorem repository_optimum (g : Project S V A) (keys : List S) (edits : List A)
    (p : S → Plan) :
    bill g keys edits (fun s => oracle (g.price s)) ≤ bill g keys edits p := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons s keys ih =>
    simp only [bill, List.map_cons, List.sum_cons] at *
    exact Nat.add_le_add (oracle_optimal _ _ _) ih

/-- Arbitrary repeated edits, heterogeneous rebuild prices and graph-shaped
invalidations. Compare with *any* independent offline action sequence. -/
theorem repository_bound (g : Project S V A) (keys : List S) (edits : List A)
    (p : S → Plan) :
    bill g keys edits (fun s => threshold (g.price s)) + fixedFees g keys edits ≤
      2 * bill g keys edits p := by
  induction keys with
  | nil => simp [bill, fixedFees]
  | cons s keys ih =>
    have h := threshold_bound (g.price s) (p s) (trace g s edits)
    simp only [bill, fixedFees, List.map_cons, List.sum_cons] at *
    omega

end Repository
end Reuse
