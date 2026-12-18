import EditCost.Information.Pairwise

/-!
# Eight tests for 32 to 35 binary flags

Every row is feasible. A failure, wherever observed, can be forced by
fixing at most two flags (the promise in `Pairwise.Local`). A single
Boolean observation per test suffices. We sharpen the counting argument
by deleting a row before counting the signed columns. This elementary
bound is weaker in general than the classical binary strength-two theorem
of Katona and Kleitman–Spencer (1973), but it settles the example.
-/

namespace PairSharp

open Pairwise
open Behavior (Config configs config_complete config_count config_unique length_of_cover)

variable {α : Type}

private theorem agree {rs : List (Row α)} {g h : Row α → Bool}
    (eq : signature rs g = signature rs h) : ∀ r ∈ rs, g r = h r := by
  induction rs with
  | nil => simp
  | cons u us ih =>
    simp only [signature, Config.bit.injEq] at eq
    exact fun r hr => (List.mem_cons.mp hr).elim
      (fun e => e.symm ▸ eq.1) (ih eq.2 r)

/-- Every ordered pair of distinct signed columns has a row on which
the first equals one and the second equals zero. -/
theorem witness (rows : List (Row α)) (cover : Covers rows)
    (p q : Bool × α) (diff : p ≠ q) :
    ∃ r ∈ rows, r p.2 = p.1 ∧ r q.2 ≠ q.1 := by
  classical
  by_cases same : p.2 = q.2
  · obtain ⟨r, hr, hx, _⟩ := cover p.2 p.2 (fun _ => p.1)
    refine ⟨r, hr, hx, ?_⟩
    intro hy
    exact diff (Prod.ext (hx.symm.trans ((congrArg r same).trans hy)) same)
  · obtain ⟨r, hr, hx, hy⟩ := cover p.2 q.2 (fun z => if z = p.2 then p.1 else !q.1)
    refine ⟨r, hr, by simpa using hx, ?_⟩
    rw [hy, if_neg (Ne.symm same)]
    simp

/-- Discarding any first row preserves distinctness. Otherwise both
opposite discrepancies would have to be witnessed by that same row. -/
theorem puncture_injective (u : Row α) (rs : List (Row α)) (cover : Covers (u :: rs))
    (p q : Bool × α) (eq : column rs p = column rs q) : p = q := by
  have same : ∀ r ∈ rs, decide (r p.2 = p.1) = decide (r q.2 = q.1) := agree eq
  apply Classical.byContradiction
  intro diff
  obtain ⟨v, hv, hp, hq⟩ := witness _ cover p q diff
  obtain ⟨w, hw, hq', hp'⟩ := witness _ cover q p (Ne.symm diff)
  have vu : v = u := (List.mem_cons.mp hv).resolve_right (by
    intro hm
    have h := same v hm
    simp [hp, hq] at h)
  have wu : w = u := (List.mem_cons.mp hw).resolve_right (by
    intro hm
    have h := same w hm
    simp [hp', hq'] at h)
  subst v w
  exact hp' hp

/-- A second flag can be set opposite to its value in the discarded row.
Consequently every signed column still contains a one. -/
theorem puncture_nonzero (u : Row α) (rs : List (Row α)) (cover : Covers (u :: rs))
    (other : ∀ x : α, ∃ y, x ≠ y) (p : Bool × α) :
    column rs p ≠ signature rs (fun _ => false) := by
  classical
  intro eq
  obtain ⟨y, diff⟩ := other p.2
  obtain ⟨r, hr, hx, hy⟩ := cover p.2 y (fun z => if z = p.2 then p.1 else !u y)
  have tail : r ∈ rs := (List.mem_cons.mp hr).resolve_left (by
    intro h
    subst r
    simp [Ne.symm diff] at hy)
  have e := agree eq r tail
  simp [hx] at e

private def signed (flags : List α) :=
  flags.map (Prod.mk false) ++ flags.map (Prod.mk true)

private theorem unique_signed (flags : List α) (unique : flags.Nodup) :
    (signed flags).Nodup := by
  rw [signed, List.Nodup, List.pairwise_append]
  refine ⟨List.Pairwise.map _ (by simp) unique, List.Pairwise.map _ (by simp) unique, ?_⟩
  intro x hx y hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
  simp

private theorem another (flags : List α) (unique : flags.Nodup) (many : 2 ≤ flags.length) :
    ∀ x : α, ∃ y, x ≠ y := by
  cases flags with
  | nil => simp at many
  | cons a rest =>
    cases rest with
    | nil => simp at many
    | cons b _ =>
      have ne : a ≠ b := by
        intro e
        exact (List.nodup_cons.mp unique).1 (List.mem_cons.mpr (.inl e))
      intro x
      by_cases h : x = a
      · exact ⟨b, h ▸ ne⟩
      · exact ⟨a, h⟩

/-- The 2k signed columns and the zero column all fit after discarding
one of the q rows, so 2k + 1 ≤ 2^(q−1). -/
theorem punctured_count (rows : List (Row α)) (cover : Covers rows)
    (flags : List α) (unique : flags.Nodup) (many : 2 ≤ flags.length) :
    2 * flags.length + 1 ≤ 2^(rows.length-1) := by
  cases rows with
  | nil => exact cover_count [] cover flags unique
  | cons u rs =>
    let words := signature rs (fun _ => false) :: (signed flags).map (column rs)
    have nodup : words.Nodup := by
      apply List.nodup_cons.mpr
      constructor
      · intro mem
        obtain ⟨p, _, eq⟩ := List.mem_map.mp mem
        exact puncture_nonzero u rs cover (another flags unique many) p eq
      · exact List.Pairwise.map _
          (fun p q ne eq => ne (puncture_injective u rs cover p q eq)) (unique_signed flags unique)
    have cap := length_of_cover nodup (fun x _ => config_complete x)
    simpa [words, signed, config_count, Nat.two_mul] using cap

/-- With at least 2^d distinct flags for d ≥ 1, even adaptive editors
need at least d+3 tests on the clean instance. -/
theorem adaptive_lower (t : Editor α) (ok : Correct t)
    (flags : List α) (unique : flags.Nodup) (d : Nat) (pos : 1 ≤ d)
    (many : 2^d ≤ flags.length) : d + 3 ≤ cost t clean := by
  have two : 2 ≤ flags.length := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) pos) many
  have lower := punctured_count (clearRows t) (coverage_needed t ok) flags unique two
  rw [clear_length] at lower
  have cmp : 2^(d+1) < 2^(cost t clean - 1) := by
    rw [Nat.pow_succ]
    omega
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp cmp
  omega

/-- Each flag uses four rows containing the common row 0. The masks
enumerate all 35 ways to choose the remaining three rows among 1,…,7. -/
def mask (x : Fin 35) : Nat :=
  [15, 23, 39, 71, 135, 27, 43, 75, 139, 51, 83, 147, 99, 163, 195,
   29, 45, 77, 141, 53, 85, 149, 101, 165, 197, 57, 89, 153, 105,
   169, 201, 113, 177, 209, 225][x.val]'(by change x.val < 35; exact x.isLt)

def design : List (Row (Fin 35)) :=
  (List.range 8).map (fun i x => (mask x).testBit i)

set_option maxHeartbeats 4000000 in
/-- Finite construction checked by Lean kernel reduction. -/
theorem design_check :
    ∀ x y : Fin 35, ∀ a b : Bool, (x = y → a = b) →
      design.any (fun r => decide (r x = a ∧ r y = b)) = true := by
  decide +kernel

/-- An eight-row test suite exists for any injection into 35 columns. -/
theorem eight_upper (label : α → Fin 35) (inj : ∀ x y, label x = label y → x = y) :
    ∃ t : Editor α, Correct t ∧ ∀ f, Local f → cost t f ≤ 8 := by
  apply (budget_iff_cover _ _).mpr
  refine ⟨design.map (fun u x => u (label x)), ?_, by simp [design]⟩
  intro x y r
  obtain ⟨u, hu, h⟩ := List.any_eq_true.mp
    (design_check (label x) (label y) (r x) (r y) (fun e => congrArg r (inj x y e)))
  exact ⟨fun z => u (label z), List.mem_map.mpr ⟨u, hu, rfl⟩, of_decide_eq_true h⟩

/-- Sharp adaptive threshold for any universe with 32 to 35 flags. -/
theorem threshold (flags : List α) (unique : flags.Nodup) (complete : ∀ x, x ∈ flags)
    (lo : 32 ≤ flags.length) (hi : flags.length ≤ 35) (q : Nat) :
    (∃ t : Editor α, Correct t ∧ ∀ f, Local f → cost t f ≤ q) ↔ 8 ≤ q := by
  constructor
  · rintro ⟨t, ok, bound⟩
    exact Nat.le_trans (adaptive_lower t ok flags unique 5 (by decide) lo)
      (bound clean (by simp [Local, clean]))
  · intro h
    have slots : ∀ x, ∃ i, flags.get i = x := fun x => List.mem_iff_get.mp (complete x)
    let label (x : α) := Fin.castLE hi (Classical.choose (slots x))
    have inj : ∀ x y, label x = label y → x = y := by
      intro x y eq
      have same : Classical.choose (slots x) = Classical.choose (slots y) :=
        Fin.ext (congrArg (@Fin.val 35) eq)
      exact (Classical.choose_spec (slots x)).symm.trans
        ((congrArg flags.get same).trans (Classical.choose_spec (slots y)))
    obtain ⟨t, ok, bd⟩ := eight_upper label inj
    exact ⟨t, ok, fun f hf => Nat.le_trans (bd f hf) h⟩

/-- In the original bit-label representation, five bits name 32 flags. -/
theorem exact_thirty_two (q : Nat) :
    (∃ t : Editor (Config 5), Correct t ∧ ∀ f, Local f → cost t f ≤ q) ↔ 8 ≤ q :=
  threshold (configs 5) (config_unique 5) config_complete
    (by rw [config_count]; decide) (by rw [config_count]; decide) q

end PairSharp
