import EditCost.Foundations.Behavior

/-!
# A one-bit edit with independent interaction blocks

A row picks one value in the finite nonempty domain of every block.
Every row is feasible. A failing behavior has the promise that each
failure can be forced by one block value, though the responsible block
can differ across failures. A query returns a single Boolean. Correctness
requires enabling exactly when no row fails.

For any index type, a budget works exactly when it bounds every domain.
Thus on finite nonempty families the optimum is their maximum. A block
of w binary settings has domain size 2^w. The empty family has no allowed
failures, so zero tests suffice. The editor knows the blocks in advance.
-/

namespace Blocks

variable {ι : Type}

abbrev Row (q : ι → Nat) := (i : ι) → Fin (q i)
abbrev Failures (q : ι → Nat) := Row q → Bool

variable {q : ι → Nat}

def Local (f : Failures q) : Prop :=
  ∀ r, f r = true → ∃ i : ι, ∀ u : Row q, u i = r i → f u = true

inductive Editor (q : ι → Nat) where
  | finish (enable : Bool)
  | ask (r : Row q) (next : Bool → Editor q)

def edit : Editor q → Failures q → Bool
  | .finish b, _ => b
  | .ask r next, f => edit (next (f r)) f

def cost : Editor q → Failures q → Nat
  | .finish _, _ => 0
  | .ask r next, f => cost (next (f r)) f + 1

def Correct (t : Editor q) :=
  ∀ f, Local f → (edit t f = true ↔ ∀ r, f r = false)

def Within (q : ι → Nat) (n : Nat) :=
  ∃ t : Editor q, Correct t ∧ ∀ f, Local f → cost t f ≤ n

def clean : Failures q := fun _ => false

def trace : Editor q → List (Row q)
  | .finish _ => []
  | .ask r next => r :: trace (next false)

theorem trace_length (t : Editor q) : (trace t).length = cost t clean := by
  induction t with
  | finish => rfl
  | ask r next ih => exact congrArg Nat.succ (ih false)

private theorem same_edit (t : Editor q) (f : Failures q)
    (h : ∀ r ∈ trace t, f r = false) : edit t f = edit t clean := by
  induction t with
  | finish => rfl
  | ask r next ih =>
    rw [edit, edit, h r (by simp [trace])]
    exact ih false (fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- All blocks advance simultaneously, cycling as needed. -/
def probe (positive : ∀ i, 0 < q i) (j : Nat) : Row q :=
  fun i => ⟨j % q i, Nat.mod_lt _ (positive i)⟩

theorem probe_hits (positive : ∀ i, 0 < q i) (i : ι) (v : Fin (q i)) :
    probe positive v.val i = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)

/-- If a value was missed, the editor could have been facing a failure
forced precisely by that value. -/
theorem necessary (positive : ∀ i, 0 < q i) (t : Editor q) (ok : Correct t)
    (i : ι) (v : Fin (q i)) : ∃ r ∈ trace t, r i = v := by
  let f : Failures q := fun r => decide (r i = v)
  have hf : Local f := by
    intro r hit
    exact ⟨i, fun u eq => decide_eq_true (eq.trans (of_decide_eq_true hit))⟩
  have enabled : edit t clean = true :=
    (ok clean (by simp [Local, clean])).mpr (fun _ => rfl)
  apply Classical.byContradiction
  intro missing
  have missed : ∀ r ∈ trace t, f r = false := by
    intro r hr
    exact Bool.eq_false_iff.mpr (fun hit => missing ⟨r, hr, of_decide_eq_true hit⟩)
  have no := (ok f hf).mp ((same_edit t f missed).trans enabled) (probe positive v.val)
  simp [f, probe_hits positive i v] at no

/-- Every domain is a lower bound on the clean path of any correct editor. -/
theorem clean_lower (positive : ∀ i, 0 < q i) (t : Editor q) (ok : Correct t)
    (i : ι) : q i ≤ cost t clean := by
  have unique : (List.finRange (q i)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb lt
    rw [List.getElem_finRange, List.getElem_finRange]
    exact Fin.ne_of_val_ne (Nat.ne_of_lt lt)
  have cov : ∀ v ∈ List.finRange (q i), v ∈ (trace t).map (fun r => r i) :=
    fun v _ => List.mem_map.mpr (necessary positive t ok i v)
  simpa [trace_length] using Behavior.length_of_cover unique cov

def scan : List (Row q) → Editor q
  | [] => .finish true
  | r :: rs => .ask r (fun hit => if hit then .finish false else scan rs)

theorem scan_cost (rs : List (Row q)) (f : Failures q) :
    cost (scan rs) f ≤ rs.length := by
  induction rs with
  | nil => simp [scan, cost]
  | cons r rs ih =>
    cases h : f r <;> simp [scan, cost, h, ih]

theorem scan_accepts (rs : List (Row q)) (f : Failures q) :
    edit (scan rs) f = true ↔ ∀ u ∈ rs, f u = false := by
  induction rs with
  | nil => simp [scan, edit]
  | cons r rs ih =>
    cases h : f r <;> simp [scan, edit, h, ih]

/-- The same rows cover all blocks. A failure would force one of those
rows to fail because every value in every domain appears at least once. -/
theorem parallel_upper (positive : ∀ i, 0 < q i) (n : Nat) (bound : ∀ i, q i ≤ n) :
    Within q n := by
  let rows := (List.range n).map (probe positive)
  refine ⟨scan rows, ?_, fun f _ => Nat.le_trans (scan_cost rows f) (by simp [rows])⟩
  intro f hf
  rw [scan_accepts]
  constructor
  · intro passed r
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨i, force⟩ := hf r bad
    have mem : probe positive (r i).val ∈ rows := List.mem_map.mpr
      ⟨(r i).val, List.mem_range.mpr (Nat.lt_of_lt_of_le (r i).isLt (bound i)), rfl⟩
    exact Bool.false_ne_true ((passed _ mem).symm.trans (force _ (probe_hits positive i (r i))))
  · exact fun good r _ => good r

theorem budget_iff (positive : ∀ i, 0 < q i) (n : Nat) :
    Within q n ↔ ∀ i, q i ≤ n := by
  constructor
  · rintro ⟨t, ok, bd⟩ i
    exact Nat.le_trans (clean_lower positive t ok i) (bd clean (by simp [Local, clean]))
  · exact parallel_upper positive n

theorem binary_budget (width : ι → Nat) (n : Nat) :
    Within (fun i => 2^(width i)) n ↔ ∀ i, 2^(width i) ≤ n :=
  budget_iff (fun i => Nat.two_pow_pos (width i)) n

/-- If a widest block exists, exactly 2^w tests are needed, with w its width. -/
theorem widest (width : ι → Nat) (j : ι) (largest : ∀ i, width i ≤ width j) (n : Nat) :
    Within (fun i => 2^(width i)) n ↔ 2^(width j) ≤ n := by
  rw [binary_budget]
  exact ⟨fun h => h j, fun h i => Nat.le_trans (Nat.pow_le_pow_right (by decide) (largest i)) h⟩

/-- A power-of-two budget fits exactly when no block is wider than its exponent. -/
theorem power_budget (width : ι → Nat) (d : Nat) :
    Within (fun i => 2^(width i)) (2^d) ↔ ∀ i, width i ≤ d := by
  rw [binary_budget]
  constructor
  · intro h i
    exact Nat.le_of_not_lt (fun bad =>
      Nat.not_lt_of_le (h i) ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr bad))
  · exact fun h i => Nat.pow_le_pow_right (by decide) (h i)

end Blocks
