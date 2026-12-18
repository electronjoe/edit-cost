import EditCost.Information.PairSharp

/-!
# Testing an arbitrary known graph of possible interactions

The vertices are flags. Every failure can be forced by one setting or the
settings at the endpoints of an edge. The graph is supplied to the editor,
all Boolean assignments are feasible, and each test returns one bit. An
edge need only be given in one direction. Either direction means that
the corresponding endpoints must be tested together.

These are covering arrays on graphs. A proper coloring lifts a smaller
suite, and every suite gives a coloring by normalized column signatures.
The lower bound below does not assume any large clique. In particular,
graphs of chromatic number 19–35 need exactly eight tests, regardless
of their numbers of vertices.
-/

namespace SparsePairs

open Pairwise (Row Editor Failures clean cost edit scan clearRows)
open Behavior (Config configs config_count config_complete config_unique)

variable {α β : Type}

/-- The one-flag case x=y is always allowed, even for isolated vertices. -/
def Local (E : α → α → Prop) (f : Failures α) : Prop :=
  ∀ r, f r = true → ∃ x y : α, (x = y ∨ E x y) ∧
    ∀ u : Row α, u x = r x → u y = r y → f u = true

def Correct (E : α → α → Prop) (t : Editor α) : Prop :=
  ∀ f, Local E f → (edit t f = true ↔ ∀ r, f r = false)

def Within (E : α → α → Prop) (q : Nat) : Prop :=
  ∃ t : Editor α, Correct E t ∧ ∀ f, Local E f → cost t f ≤ q

def Covers (E : α → α → Prop) (rows : List (Row α)) : Prop :=
  ∀ x y : α, (x = y ∨ E x y) → ∀ a b : Bool, (x = y → a = b) →
    ∃ u ∈ rows, u x = a ∧ u y = b

/-- A proper coloring with at most n colors. -/
def Colorable (E : α → α → Prop) (n : Nat) : Prop :=
  ∃ label : α → Fin n, ∀ x y, x ≠ y → E x y → label x ≠ label y

variable {E : α → α → Prop} {F : β → β → Prop} {q : Nat}

private theorem same_edit (t : Editor α) (f : Failures α)
    (h : ∀ r ∈ clearRows t, f r = false) : edit t f = edit t clean := by
  induction t with
  | finish => rfl
  | ask r next ih =>
    rw [edit, edit, h r (by simp [Pairwise.clearRows])]
    exact ih false (fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- The path on a clean instance must cover every allowed pair of values. -/
theorem necessary (t : Editor α) (ok : Correct E t) : Covers E (clearRows t) := by
  classical
  intro x y valid a b agree
  let f : Failures α := fun u => decide (u x = a ∧ u y = b)
  have hf : Local E f := by
    intro u fail
    obtain ⟨hx, hy⟩ := of_decide_eq_true fail
    exact ⟨x, y, valid, fun v vx vy => decide_eq_true ⟨vx.trans hx, vy.trans hy⟩⟩
  have enabled : edit t clean = true :=
    (ok clean (by simp [Local, Pairwise.clean])).mpr (fun _ => rfl)
  apply Classical.byContradiction
  intro missing
  have unseen : ∀ u ∈ clearRows t, f u = false := by
    intro u hu
    apply Bool.eq_false_iff.mpr
    exact fun hit => missing ⟨u, hu, of_decide_eq_true hit⟩
  let r : Row α := fun z => if z = x then a else b
  have h : r y = b := by
    by_cases eq : y = x
    · simp [r, eq, agree eq.symm]
    · simp [r, eq]
  have no := (ok f hf).mp ((same_edit t f unseen).trans enabled) r
  have yes : f r = true := decide_eq_true ⟨by simp [r], h⟩
  exact Bool.false_ne_true (no.symm.trans yes)

/-- A graph cover is sufficient by fixed scanning, including for unary effects. -/
theorem sufficient (rs : List (Row α)) (hc : Covers E rs) : Correct E (scan rs) := by
  intro f hf
  rw [Pairwise.scan_accepts]
  constructor
  · intro passed r
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨x, y, valid, forces⟩ := hf r bad
    obtain ⟨u, hu, hx, hy⟩ := hc x y valid (r x) (r y) (congrArg r)
    exact Bool.false_ne_true ((passed u hu).symm.trans (forces u hx hy))
  · exact fun good u _ => good u

theorem budget_iff : Within E q ↔ ∃ rs : List (Row α), Covers E rs ∧ rs.length ≤ q := by
  constructor
  · rintro ⟨t, ok, bound⟩
    exact ⟨clearRows t, necessary t ok, Nat.le_trans (Nat.le_of_eq (Pairwise.clear_length t))
      (bound clean (by simp [Local, Pairwise.clean]))⟩
  · rintro ⟨rs, cover, length⟩
    exact ⟨scan rs, sufficient rs cover, fun f _ => Nat.le_trans (Pairwise.scan_cost rs f) length⟩

/-- Homomorphisms between loop-deleted graphs transfer testing budgets
in the reverse direction, regardless of the numbers of vertices. -/
theorem pullback (φ : α → β)
    (hom : ∀ x y, x ≠ y → E x y → φ x ≠ φ y ∧ F (φ x) (φ y))
    (h : Within F q) : Within E q := by
  obtain ⟨rs, hc, len⟩ := budget_iff.mp h
  apply budget_iff.mpr
  refine ⟨rs.map (fun r x => r (φ x)), ?_, by simpa using len⟩
  intro x y valid a b agree
  have lift : (φ x = φ y ∨ F (φ x) (φ y)) ∧ (φ x = φ y → a = b) := by
    by_cases eq : x = y
    · exact ⟨.inl (congrArg φ eq), fun _ => agree eq⟩
    · obtain ⟨hne, e⟩ := hom x y eq (valid.resolve_left eq)
      exact ⟨.inr e, fun z => (hne z).elim⟩
  obtain ⟨r, hr, hx, hy⟩ := hc (φ x) (φ y) lift.1 a b lift.2
  exact ⟨fun z => r (φ z), List.mem_map.mpr ⟨r, hr, rfl⟩, hx, hy⟩

private theorem from_coloring {n : Nat} (h : Colorable E n)
    (base : ∃ t : Editor (Fin n), Pairwise.Correct t ∧
      ∀ f, Pairwise.Local f → cost t f ≤ q) : Within E q := by
  obtain ⟨label, proper⟩ := h
  apply pullback (F := fun _ _ => True) label (fun x y ne e => ⟨proper x y ne e, trivial⟩)
  obtain ⟨t, ok, bd⟩ := base
  have valid : ∀ f : Failures (Fin n), Local (fun _ _ => True) f → Pairwise.Local f := by
    intro f hf u hit
    obtain ⟨x, y, _, forced⟩ := hf u hit
    exact ⟨x, y, forced⟩
  exact ⟨t, fun f hf => ok f (valid f hf), fun f hf => bd f (valid f hf)⟩

/-- With a 2^d-colorable graph, 2d+2 tests suffice. -/
theorem color_upper (d : Nat) (h : Colorable E (2^d)) : Within E (2*d+2) := by
  let valid (i : Fin (2^d)) : i.val < (configs d).length := by rw [config_count]; exact i.isLt
  let label := fun i : Fin (2^d) => (configs d)[i.val]'(valid i)
  have separated : ∀ i j : Fin (2^d), i.val < j.val → label i ≠ label j :=
    fun i j lt => List.pairwise_iff_getElem.mp (config_unique d) _ _ (valid i) (valid j) lt
  apply from_coloring h
  apply Pairwise.labeled_upper label
  intro x y eq
  have nlt : ¬x.val < y.val := fun lt => separated x y lt eq
  have ngt : ¬y.val < x.val := fun lt => separated y x lt eq.symm
  exact Fin.ext (by omega)

/-- Use the 35-column construction from PairSharp. -/
theorem color_upper_eight (h : Colorable E 35) : Within E 8 :=
  from_coloring h (PairSharp.eight_upper id (fun _ _ eq => eq))

private theorem sig_agree {rs : List (Row α)} {g h : Row α → Bool}
    (eq : Pairwise.signature rs g = Pairwise.signature rs h) :
    ∀ r ∈ rs, g r = h r := by
  induction rs with
  | nil => simp
  | cons u us ih =>
    simp only [Pairwise.signature, Config.bit.injEq] at eq
    exact fun r hr => (List.mem_cons.mp hr).elim
      (fun e => e.symm ▸ eq.1) (ih eq.2 r)

/-- Encode a column by its discrepancies with the first row, excluding
the first two rows from the code. -/
def code (u : Row α) (rs : List (Row α)) (x : α) : Config rs.length :=
  Pairwise.signature rs (fun r => decide (r x ≠ u x))

private theorem code_nonzero (u v : Row α) (rs : List (Row α)) (x y : α)
    (pairs : ∀ a b : Bool, ∃ r ∈ u :: v :: rs, r x = a ∧ r y = b) :
    code u rs x ≠ Pairwise.signature rs (fun _ => false) := by
  intro eq
  obtain ⟨r, hr, hx, hy⟩ := pairs (!u x) (!v y)
  have mem : r ∈ rs := by
    rcases List.mem_cons.mp hr with hu | rest
    · subst r; simp at hx
    · rcases List.mem_cons.mp rest with hv | tail
      · subst r; simp at hy
      · exact tail
  have e := sig_agree eq r mem
  simp [hx] at e

private theorem code_ne (u v : Row α) (rs : List (Row α)) (x y : α)
    (pairs : ∀ a b : Bool, ∃ r ∈ u :: v :: rs, r x = a ∧ r y = b) :
    code u rs x ≠ code u rs y := by
  intro eq
  obtain ⟨r, hr, rx, ry⟩ := pairs (!u x) (u y)
  obtain ⟨s, hs, sx, sy⟩ := pairs (u x) (!u y)
  have rv : r = v := by
    rcases List.mem_cons.mp hr with hu | rest
    · subst r; simp at rx
    · rcases List.mem_cons.mp rest with hv | tail
      · exact hv
      · have e := sig_agree eq r tail
        simp [rx, ry] at e
  have sv : s = v := by
    rcases List.mem_cons.mp hs with hu | rest
    · subst s; simp at sy
    · rcases List.mem_cons.mp rest with hv | tail
      · exact hv
      · have e := sig_agree eq s tail
        simp [sx, sy] at e
  subst r s
  simp [sx] at rx

/-- Isolated vertices may use a default color even if their code is
outside the palette. Every endpoint of a real edge gets a genuine code. -/
private theorem finite_colors {γ : Type} (palette : List γ) (n : Nat) (nz : 0 < n)
    (bound : palette.length ≤ n) (c : α → γ)
    (ok : ∀ x y, x ≠ y → E x y →
      c x ≠ c y ∧ c x ∈ palette ∧ c y ∈ palette) : Colorable E n := by
  classical
  have ranks : ∀ z : γ, ∃ i : Fin n, z ∈ palette → palette[i.val]? = some z := by
    intro z
    by_cases hm : z ∈ palette
    · obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hm
      exact ⟨⟨i, Nat.lt_of_lt_of_le hi bound⟩, fun _ => List.getElem?_eq_some_iff.mpr ⟨hi, eq⟩⟩
    · exact ⟨⟨0, nz⟩, fun hz => (hm hz).elim⟩
  refine ⟨fun x => Classical.choose (ranks (c x)), ?_⟩
  intro x y ne e eq
  obtain ⟨diff, hx, hy⟩ := ok x y ne e
  have first := Classical.choose_spec (ranks (c x)) hx
  have second := Classical.choose_spec (ranks (c y)) hy
  change Classical.choose (ranks (c x)) = Classical.choose (ranks (c y)) at eq
  rw [eq] at first
  exact diff (Option.some.inj (first.symm.trans second))

/-- Any q-test strategy with q≥3 induces a coloring with at most
2^(q−2)−1 colors. The normalization discards the first row, the two
opposite discrepancies cannot both occur only in the second row, and
the zero code is impossible for endpoints of any edge. -/
theorem color_obstruction (q : Nat) (enough : 3 ≤ q) (h : Within E q) :
    Colorable E (2^(q-2) - 1) := by
  obtain ⟨rows, cover, le⟩ := budget_iff.mp h
  have padded : ∃ rs : List (Row α), Covers E rs ∧ rs.length = q := by
    refine ⟨rows ++ List.replicate (q - rows.length) (fun _ => false), ?_, ?_⟩
    · intro x y valid a b agree
      obtain ⟨r, hr, hx, hy⟩ := cover x y valid a b agree
      exact ⟨r, List.mem_append_left _ hr, hx, hy⟩
    · simp only [List.length_append, List.length_replicate]
      omega
  obtain ⟨_ | ⟨u, _ | ⟨v, rs⟩⟩, hc, len⟩ := padded
  · simp at len; omega
  · simp at len; omega
  simp only [List.length_cons] at len
  have size : rs.length = q - 2 := by omega
  let zero := Pairwise.signature rs (fun _ => false)
  let palette := (configs rs.length).erase zero
  have count : palette.length = 2^(q-2) - 1 := by
    unfold palette
    rw [List.length_erase_of_mem (config_complete zero), config_count, size]
  have pos : 0 < 2^(q-2) - 1 := by
    have hh : 2^1 ≤ 2^(q-2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  apply finite_colors palette _ pos (Nat.le_of_eq count) (code u rs)
  intro x y ne e
  have pairs : ∀ a b : Bool, ∃ r ∈ u :: v :: rs, r x = a ∧ r y = b :=
    fun a b => hc x y (.inr e) a b (fun eq => (ne eq).elim)
  have rev : ∀ a b : Bool, ∃ r ∈ u :: v :: rs, r y = a ∧ r x = b := by
    intro a b
    obtain ⟨r, hr, hx, hy⟩ := pairs b a
    exact ⟨r, hr, hy, hx⟩
  exact ⟨code_ne u v rs x y pairs,
    (List.mem_erase_of_ne (code_nonzero u v rs x y pairs)).mpr (config_complete _),
    (List.mem_erase_of_ne (code_nonzero u v rs y x rev)).mpr (config_complete _)⟩

theorem monotone (h : Within E q) {s : Nat} (le : q ≤ s) : Within E s := by
  obtain ⟨t, ok, bd⟩ := h
  exact ⟨t, ok, fun f hf => Nat.le_trans (bd f hf) le⟩

/-- Exact minimum for every bipartite graph with a non-loop edge. -/
theorem bipartite (h : Colorable E 2) (edge : ∃ x y, x ≠ y ∧ E x y) :
    Within E q ↔ 4 ≤ q := by
  constructor
  · intro can
    apply Classical.byContradiction
    intro small
    obtain ⟨label, proper⟩ := color_obstruction 3 (by decide) (monotone can (by omega))
    obtain ⟨x, y, xy, e⟩ := edge
    apply proper x y xy e
    exact Fin.ext (by have := (label x).isLt; have := (label y).isLt; omega)
  · exact fun le => monotone (color_upper 1 h) le

/-- The 32–35 interval is about the number of colors, not just vertices. -/
theorem eight_threshold (upper : Colorable E 35) (lower : ¬Colorable E 31) :
    Within E q ↔ 8 ≤ q := by
  constructor
  · intro can
    apply Classical.byContradiction
    intro small
    exact lower (color_obstruction 7 (by decide) (monotone can (by omega)))
  · exact fun le => monotone (color_upper_eight upper) le

/-!
## A sharper obstruction specific to seven rows

Meagher and Stevens, Covering arrays on graphs (2005), DOI
10.1016/j.jctb.2005.03.005, obtain a more general result via qualitative
independence graphs. Here a small explicit coloring certificate suffices.
Normalize each column by flipping all bits when the first entry is one.
The remaining six entries encode one of 64 possible words. The table
below groups these words into 18 colors. A common color excludes at least
one of the patterns 10, 01 or 11. This can be verified on 64×64 pairs.
-/

def color18 (x : Fin 64) : Fin 18 :=
  ([17, 17, 4, 17, 15, 15, 4, 17, 11, 11, 5, 5, 1, 11, 4, 5,
    7, 7, 8, 8, 16, 15, 16, 16, 3, 7, 3, 8, 1, 11, 4, 4,
    1, 1, 14, 1, 2, 2, 14, 2, 6, 6, 15, 6, 12, 12, 14, 14,
    9, 9, 13, 9, 10, 10, 13, 13, 0, 7, 3, 3, 0, 7, 0, 0] : List (Fin 18))[x.val]'(by change x.val < 64; exact x.isLt)

def entry (x : Fin 64) (i : Fin 6) : Bool := x.val.testBit i.val

def hasPair (x y : Fin 64) (a b : Bool) : Bool :=
  (List.finRange 6).any (fun i => decide (entry x i = a ∧ entry y i = b))

set_option maxHeartbeats 5000000 in
theorem color18_check :
    ∀ x y : Fin 64, color18 x = color18 y →
      hasPair x y true false = true →
      hasPair x y false true = true →
      hasPair x y true true = true → False := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem words_check :
    ∀ a b c d e f : Bool, (List.finRange 64).any (fun k => decide (
       entry k 0 = a ∧ entry k 1 = b ∧ entry k 2 = c ∧
       entry k 3 = d ∧ entry k 4 = e ∧ entry k 5 = f)) = true := by
  decide +kernel

private theorem encode (g : Fin 6 → Bool) : ∃ k : Fin 64, ∀ i, entry k i = g i := by
  obtain ⟨k, _, yes⟩ := List.any_eq_true.mp (words_check (g 0) (g 1) (g 2) (g 3) (g 4) (g 5))
  obtain ⟨a,b,c,d,e,f⟩ := of_decide_eq_true yes
  refine ⟨k, ?_⟩
  intro i
  have all : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  rcases all i with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem onto (u : Row α) (rs : List (Row α)) (len : rs.length = 6)
    (hc : Covers E (u::rs)) : Colorable E 18 := by
  let row : Fin 6 → Row α := fun i => rs.get (Fin.cast len.symm i)
  let g : α → Fin 6 → Bool := fun x i => decide (row i x ≠ u x)
  let word := fun x => Classical.choose (encode (g x))
  have repr : ∀ x i, entry (word x) i = decide (row i x ≠ u x) :=
    fun x => Classical.choose_spec (encode (g x))
  refine ⟨fun x => color18 (word x), ?_⟩
  intro x y ne edge eq
  have pair : ∀ a b : Bool, (a = true ∨ b = true) → hasPair (word x) (word y) a b = true := by
    intro a b mixed
    let val (v d : Bool) := if d then !v else v
    have shift : ∀ v d : Bool, decide (val v d ≠ v) = d := by decide
    obtain ⟨r, hr, hx, hy⟩ := hc x y (.inr edge) (val (u x) a) (val (u y) b)
      (fun h => (ne h).elim)
    have tx : decide (r x ≠ u x) = a := by rw [hx]; exact shift _ _
    have ty : decide (r y ≠ u y) = b := by rw [hy]; exact shift _ _
    have tail : r ∈ rs := (List.mem_cons.mp hr).resolve_left (by
      intro same
      subst r
      simp [← tx, ← ty] at mixed)
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp tail
    let i : Fin 6 := Fin.cast len k
    have rowi : row i = r := hk
    have mem : i ∈ List.finRange 6 :=
      List.mem_iff_getElem.mpr ⟨i.val, by simp, by rw [List.getElem_finRange]; rfl⟩
    apply List.any_eq_true.mpr
    refine ⟨i, mem, decide_eq_true ?_⟩
    rw [repr, repr, rowi]
    exact ⟨tx, ty⟩
  exact color18_check _ _ eq (pair true false (.inl rfl)) (pair false true (.inr rfl))
    (pair true true (.inl rfl))

/-- Seven tests give at most 18 colors, sharper than the generic 31. -/
theorem seven_obstruction (h : Within E 7) : Colorable E 18 := by
  obtain ⟨rows, cover, le⟩ := budget_iff.mp h
  have padded : ∃ rs : List (Row α), Covers E rs ∧ rs.length = 7 := by
    refine ⟨rows ++ List.replicate (7 - rows.length) (fun _ => false), ?_, ?_⟩
    · intro x y valid a b agree
      obtain ⟨r, hr, hx, hy⟩ := cover x y valid a b agree
      exact ⟨r, List.mem_append_left _ hr, hx, hy⟩
    · simp only [List.length_append, List.length_replicate]
      omega
  obtain ⟨_ | ⟨u, rs⟩, hc, len⟩ := padded
  · simp at len
  · exact onto u rs (by simpa using len) hc

/-- Exact 8 for any interaction graph with chromatic number from 19 to 35. -/
theorem sharp_eight (upper : Colorable E 35) (lower : ¬Colorable E 18) :
    Within E q ↔ 8 ≤ q := by
  constructor
  · intro can
    apply Classical.byContradiction
    intro small
    exact lower (seven_obstruction (monotone can (by omega)))
  · exact fun le => monotone (color_upper_eight upper) le

end SparsePairs
