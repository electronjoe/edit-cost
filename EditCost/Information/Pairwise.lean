import EditCost.Foundations.Behavior

/-!
# From arbitrary hidden exceptions to failure forced by two settings

A row sets every Boolean flag. All rows are feasible. The editor observes
one Boolean per test, true for a conflict, and must enable the new mode
exactly when every row is conflict-free. The only promise is that each
failure can be forced by fixing at most two flags. The responsible flags
and settings can vary from one failure to another. No dependency list is
supplied. Costs count executions and ignore the cost of constructing rows.

`budget_iff_cover` reduces exact adaptive testing to covering arrays.
`labeled_upper` gives an explicit suite of 2d+2 tests for any injective
d-bit labeling of the flags. `clean_count` and `power_lower` give the
matching logarithmic order via signed column signatures.
-/

namespace Pairwise

open Behavior (Config configs config_count config_complete config_unique length_of_cover)

abbrev Row (α : Type) := α → Bool
abbrev Failures (α : Type) := Row α → Bool

variable {α : Type} {d : Nat}

/-- Repetition x = y permits failures forced by a single flag. -/
def Local (f : Failures α) :=
  ∀ r, f r = true → ∃ x y : α, ∀ u, u x = r x → u y = r y → f u = true

def Covers (rows : List (Row α)) :=
  ∀ (x y : α) (r : Row α), ∃ u ∈ rows, u x = r x ∧ u y = r y

inductive Editor (α : Type) where
  | finish (enable : Bool)
  | ask (row : Row α) (next : Bool → Editor α)

def edit : Editor α → Failures α → Bool
  | .finish b, _ => b
  | .ask r next, f => edit (next (f r)) f

def cost : Editor α → Failures α → Nat
  | .finish _, _ => 0
  | .ask r next, f => cost (next (f r)) f + 1

def Correct (t : Editor α) :=
  ∀ f, Local f → (edit t f = true ↔ ∀ r, f r = false)

def clean : Failures α := fun _ => false

def clearRows : Editor α → List (Row α)
  | .finish _ => []
  | .ask r next => r :: clearRows (next false)

theorem clear_length (t : Editor α) : (clearRows t).length = cost t clean := by
  induction t with
  | finish => rfl
  | ask r next ih => exact congrArg Nat.succ (ih false)

private theorem same_edit (t : Editor α) (f : Failures α)
    (h : ∀ r ∈ clearRows t, f r = false) : edit t f = edit t clean := by
  induction t with
  | finish => rfl
  | ask r next ih =>
    rw [edit, edit, h r (by simp [clearRows])]
    exact ih false (fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- If the clean execution missed a pair, failure on exactly that pair
would be consistent with all its observations. -/
theorem coverage_needed (t : Editor α) (ok : Correct t) : Covers (clearRows t) := by
  intro x y r
  let f : Failures α := fun u => decide (u x = r x ∧ u y = r y)
  have hf : Local f := by
    intro u hu
    obtain ⟨a, b⟩ := of_decide_eq_true hu
    exact ⟨x, y, fun v vx vy => decide_eq_true ⟨vx.trans a, vy.trans b⟩⟩
  have enabled : edit t clean = true :=
    (ok clean (by simp [Local, clean])).mpr (fun _ => rfl)
  apply Classical.byContradiction
  intro missing
  have unseen : ∀ u ∈ clearRows t, f u = false := by
    intro u hu
    apply Bool.eq_false_iff.mpr
    exact fun hit => missing ⟨u, hu, of_decide_eq_true hit⟩
  have bad := (ok f hf).mp ((same_edit t f unseen).trans enabled) r
  simp [f] at bad

/-- Stop immediately upon observing a failure. -/
def scan : List (Row α) → Editor α
  | [] => .finish true
  | r :: rs => .ask r (fun hit => if hit then .finish false else scan rs)

theorem scan_cost (rows : List (Row α)) (f : Failures α) :
    cost (scan rows) f ≤ rows.length := by
  induction rows with
  | nil => simp [scan, cost]
  | cons r rs ih =>
    cases h : f r <;> simp [scan, cost, h, ih]

theorem scan_accepts (rows : List (Row α)) (f : Failures α) :
    edit (scan rows) f = true ↔ ∀ u ∈ rows, f u = false := by
  induction rows with
  | nil => simp [scan, edit]
  | cons r rs ih =>
    cases h : f r <;> simp [scan, edit, h, ih]

theorem coverage_sufficient (rows : List (Row α)) (cover : Covers rows) :
    Correct (scan rows) := by
  intro f hf
  rw [scan_accepts]
  constructor
  · intro passed r
    apply Bool.eq_false_iff.mpr
    intro fail
    obtain ⟨x, y, forced⟩ := hf r fail
    obtain ⟨u, hu, hx, hy⟩ := cover x y r
    have bad := forced u hx hy
    rw [passed u hu] at bad
    contradiction
  · exact fun clean' u _ => clean' u

/-- No adaptive strategy saves worst-case tests over an optimal fixed suite. -/
theorem budget_iff_cover (α : Type) (q : Nat) :
    (∃ t : Editor α, Correct t ∧ ∀ f, Local f → cost t f ≤ q) ↔
    (∃ rows : List (Row α), Covers rows ∧ rows.length ≤ q) := by
  constructor
  · rintro ⟨t, ok, bound⟩
    exact ⟨clearRows t, coverage_needed t ok,
      Nat.le_trans (Nat.le_of_eq (clear_length t)) (bound clean (by simp [Local, clean]))⟩
  · rintro ⟨rows, cover, bound⟩
    exact ⟨scan rows, coverage_sufficient rows cover,
      fun f _ => Nat.le_trans (scan_cost rows f) bound⟩

/-! ## Explicit upper bound -/

private def first : Config (d+1) → Bool
  | .bit b _ => b

private def rest : Config (d+1) → Config d
  | .bit _ xs => xs

/-- Each bit of a flag label gives one test and so does its complement. -/
def separating : (d : Nat) → List (Row (Config d))
  | 0 => []
  | d+1 => first :: (fun x => !first x) :: (separating d).map (fun u x => u (rest x))

theorem separating_size (d : Nat) : (separating d).length = 2*d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [separating, ih, Nat.mul_succ]

theorem separates (a b : Config d) (hne : a ≠ b) :
    ∃ u ∈ separating d, u a = true ∧ u b = false := by
  induction d with
  | zero => cases a; cases b; contradiction
  | succ d ih =>
    cases a with
    | bit x a =>
      cases b with
      | bit y b =>
        by_cases same : x = y
        · subst y
          have tail : a ≠ b := by rintro rfl; contradiction
          obtain ⟨u, hu, left, right⟩ := ih a b tail
          refine ⟨fun z => u (rest z), ?_, left, right⟩
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, hu, rfl⟩))
        · cases x <;> cases y <;> try contradiction
          · exact ⟨fun z => !first z, by simp [separating], rfl, rfl⟩
          · exact ⟨first, by simp [separating], rfl, rfl⟩

def suite (label : α → Config d) : List (Row α) :=
  (fun _ => false) :: (fun _ => true) :: (separating d).map (fun u x => u (label x))

theorem suite_size (label : α → Config d) : (suite label).length = 2*d+2 := by
  simp [suite, separating_size]

theorem suite_covers (label : α → Config d)
    (inj : ∀ x y, label x = label y → x = y) : Covers (suite label) := by
  intro x y r
  have distinct : r x ≠ r y → label x ≠ label y := fun neq eq => neq (congrArg r (inj _ _ eq))
  have present : ∀ u ∈ separating d, (fun z => u (label z)) ∈ suite label := by
    intro u hu
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, hu, rfl⟩))
  cases hx : r x <;> cases hy : r y
  · exact ⟨fun _ => false, by simp [suite], rfl, rfl⟩
  · obtain ⟨u, hu, a, b⟩ := separates (label y) (label x) (Ne.symm (distinct (by simp [hx, hy])))
    exact ⟨_, present u hu, b, a⟩
  · obtain ⟨u, hu, a, b⟩ := separates (label x) (label y) (distinct (by simp [hx, hy]))
    exact ⟨_, present u hu, a, b⟩
  · exact ⟨fun _ => true, by simp [suite], rfl, rfl⟩

theorem labeled_upper (label : α → Config d)
    (inj : ∀ x y, label x = label y → x = y) :
    ∃ t : Editor α, Correct t ∧ ∀ f, Local f → cost t f ≤ 2*d+2 := by
  exact (budget_iff_cover _ _).mpr ⟨suite label, suite_covers label inj, Nat.le_of_eq (suite_size label)⟩

theorem power_upper (d : Nat) :
    ∃ t : Editor (Config d), Correct t ∧ ∀ f, Local f → cost t f ≤ 2*d+2 :=
  labeled_upper (fun x => x) (fun _ _ eq => eq)

/-! ## Counting lower bound -/

/-- Encode a column of observations as a Boolean tuple. -/
def signature : (rows : List (Row α)) → (Row α → Bool) → Config rows.length
  | [], _ => .empty
  | r :: rs, g => .bit (g r) (signature rs g)

private theorem agree {rows : List (Row α)} {g h : Row α → Bool}
    (eq : signature rows g = signature rows h) : ∀ r ∈ rows, g r = h r := by
  induction rows with
  | nil => simp
  | cons u us ih =>
    simp only [signature, Config.bit.injEq] at eq
    exact fun r hr => (List.mem_cons.mp hr).elim
      (fun e => e.symm ▸ eq.1) (ih eq.2 r)

/-- For each flag, use the column indicating it is true and the column
indicating it is false. -/
def column (rows : List (Row α)) (p : Bool × α) : Config rows.length :=
  signature rows (fun r => decide (r p.2 = p.1))

theorem columns_distinct (rows : List (Row α)) (cover : Covers rows)
    (p q : Bool × α) (eq : column rows p = column rows q) : p = q := by
  classical
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := q
  have same : ∀ r ∈ rows, decide (r x = a) = decide (r y = b) := agree eq
  by_cases hxy : x = y
  · subst y
    obtain ⟨r, hr, hx, _⟩ := cover x x (fun _ => a)
    have e := same r hr
    simp [hx] at e
    exact Prod.ext e rfl
  · obtain ⟨r, hr, hx, hy⟩ := cover x y (fun z => if z = x then a else !b)
    have e := same r hr
    simp [hx, hy, Ne.symm hxy] at e

theorem column_nonzero (rows : List (Row α)) (cover : Covers rows)
    (p : Bool × α) : column rows p ≠ signature rows (fun _ => false) := by
  intro eq
  obtain ⟨r, hr, hx, _⟩ := cover p.2 p.2 (fun _ => p.1)
  have e := agree eq r hr
  simp [hx] at e

private def signedFlags (flags : List α) :=
  flags.map (Prod.mk false) ++ flags.map (Prod.mk true)

private theorem signed_unique (flags : List α) (unique : flags.Nodup) :
    (signedFlags flags).Nodup := by
  rw [signedFlags, List.Nodup, List.pairwise_append]
  refine ⟨List.Pairwise.map _ (by simp) unique, List.Pairwise.map _ (by simp) unique, ?_⟩
  intro x hx y hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
  simp

/-- The 2k signed flag columns and an extra zero column must all fit in
the 2^q possible signatures of a q-row suite. Any distinct flags suffice. -/
theorem cover_count (rows : List (Row α)) (cover : Covers rows)
    (flags : List α) (unique : flags.Nodup) : 2 * flags.length + 1 ≤ 2^rows.length := by
  let words := signature rows (fun _ => false) :: (signedFlags flags).map (column rows)
  have nodup : words.Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro mem
      obtain ⟨p, _, eq⟩ := List.mem_map.mp mem
      exact column_nonzero rows cover p eq
    · exact List.Pairwise.map _ (fun p q ne eq => ne (columns_distinct rows cover p q eq))
        (signed_unique flags unique)
  have cap := length_of_cover nodup (fun x _ => config_complete x)
  simpa [words, signedFlags, config_count, Nat.two_mul] using cap

theorem clean_count (t : Editor α) (ok : Correct t)
    (flags : List α) (unique : flags.Nodup) : 2 * flags.length + 1 ≤ 2^cost t clean := by
  have cap := cover_count (clearRows t) (coverage_needed t ok) flags unique
  rwa [clear_length] at cap

/-- With exactly 2^d flags, even the clean execution needs d+2 tests. -/
theorem power_lower (t : Editor (Config d)) (ok : Correct t) : d+2 ≤ cost t clean := by
  have cap := clean_count t ok (configs d) (config_unique d)
  rw [config_count, Nat.mul_comm, ← Nat.pow_succ] at cap
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp cap

end Pairwise
