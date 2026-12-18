import Std

/-!
# How many explicit facts must an edit inspect?

An editor chooses one of two implementations. The fast implementation is required
if every relevant consumer accepts the feature. Otherwise a compatibility
implementation is required. Allowing the compatibility implementation
unconditionally would give a constant, zero-read solution.

The editor knows the wiring. Reading a leaf's Boolean fact costs one unit.
A branch transmits the conjunction of its children, and a relay re-exports a
child. Internal nodes carry no new private facts. Repeated leaf IDs refer to
the same fact. We count reads of facts, including repeated reads, and allow
arbitrary local computation. All assignments to the independent facts are legal.
-/

namespace DependencyGraph

abbrev Facts := Nat → Bool

inductive Tree where
  | leaf (id : Nat)
  | relay (t : Tree)
  | branch (s t : Tree)
  deriving Repr

def Tree.verdict (f : Facts) : Tree → Bool
  | .leaf i => f i
  | .relay t => t.verdict f
  | .branch s t => s.verdict f && t.verdict f

def Tree.ids : Tree → List Nat
  | .leaf i => [i]
  | .relay t => t.ids
  | .branch s t => s.ids ++ t.ids

def Tree.nodes : Tree → Nat
  | .leaf _ => 1
  | .relay t => t.nodes + 1
  | .branch s t => s.nodes + t.nodes + 1

def Tree.depth : Tree → Nat
  | .leaf _ => 0
  | .relay t => t.depth + 1
  | .branch s t => max s.depth t.depth + 1

theorem verdict_all (t : Tree) (f : Facts) :
    t.verdict f = true ↔ ∀ i ∈ t.ids, f i = true := by
  induction t with
  | leaf => simp [Tree.verdict, Tree.ids]
  | relay _ ih => exact ih
  | branch s t ihs iht =>
    simp [Tree.verdict, Tree.ids, ihs, iht, or_imp, forall_and]

/-- No time or computation bound is imposed between queries. Each path
    records one execution of an adaptive deterministic editor. -/
inductive Editor where
  | done (implementation : Bool)
  | read (id : Nat) (next : Bool → Editor)

def Editor.answer (f : Facts) : Editor → Bool
  | .done result => result
  | .read i next => (next (f i)).answer f

def Editor.trace (f : Facts) : Editor → List Nat
  | .done _ => []
  | .read i next => i :: (next (f i)).trace f

def Editor.cost (e : Editor) (f : Facts) : Nat := (e.trace f).length

def Editor.correct (e : Editor) (t : Tree) : Prop := ∀ f, e.answer f = t.verdict f

theorem indistinguishable (e : Editor) (f g : Facts)
    (h : ∀ i ∈ e.trace f, f i = g i) : e.answer f = e.answer g := by
  induction e with
  | done => rfl
  | read i next ih =>
    simp only [Editor.trace, List.mem_cons] at h
    simp only [Editor.answer, ← h i (.inl rfl)]
    exact ih _ (fun j hj => h j (.inr hj))

/-- On every positive instance, every relevant fact must have been queried.
    This is a claim about all correct adaptive editors. -/
theorem must_read {e : Editor} {t : Tree} {f : Facts} (hc : e.correct t)
    (positive : t.verdict f = true) : t.ids ⊆ e.trace f := by
  intro i hi
  apply Classical.byContradiction
  intro omitted
  let g : Facts := fun j => if j = i then false else f j
  have agree : ∀ j ∈ e.trace f, f j = g j := by
    intro j hj
    have ne : j ≠ i := fun h => omitted (h ▸ hj)
    simp [g, ne]
  have hg : t.verdict g = true := by
    rw [← hc g, ← indistinguishable e f g agree, hc, positive]
  have : g i = true := (verdict_all t g).mp hg i hi
  simp [g] at this

/-- Counting a subset with no duplicate IDs remains sound even if the editor
    wastes queries by re-reading the same ID. -/
private theorem count_distinct {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, rest⟩ := List.nodup_cons.mp nd
    have hxy : x ∈ ys := sub (List.mem_cons_self ..)
    have remaining : xs ⊆ ys.erase x := by
      intro j hj
      have ne : j ≠ x := fun h => hx (h ▸ hj)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hj))
    have short := ih rest remaining
    rw [List.length_erase_of_mem hxy] at short
    have : ys ≠ [] := by intro h; simp [h] at hxy
    have pos := List.length_pos_iff.mpr this
    simp only [List.length_cons]
    omega

/-- A matching short-circuit strategy. -/
def scan : List Nat → Editor
  | [] => .done true
  | i :: rest => .read i (fun b => if b then scan rest else .done false)

theorem scan_answer (xs : List Nat) (f : Facts) :
    (scan xs).answer f = true ↔ ∀ i ∈ xs, f i = true := by
  induction xs with
  | nil => simp [scan, Editor.answer]
  | cons i rest ih =>
    cases h : f i <;> simp [scan, Editor.answer, h, ih]

theorem scan_bound (xs : List Nat) (f : Facts) : (scan xs).cost f ≤ xs.length := by
  unfold Editor.cost
  induction xs with
  | nil => simp [scan, Editor.trace]
  | cons i rest ih =>
    cases h : f i <;> simp [scan, Editor.trace, h, ih]

/-- A uniform upper bound for every binary dependency tree in this model.
    Both inequalities are simultaneously tight for a full tree with
    independent leaves. The scan need not even de-duplicate its reads. -/
theorem tree_upper (t : Tree) :
    ∃ e : Editor, e.correct t ∧ ∀ f, 2 * e.cost f ≤ t.nodes + 1 ∧
      e.cost f ≤ 2 ^ t.depth := by
  have shape : 2 * t.ids.length ≤ t.nodes + 1 ∧ t.ids.length ≤ 2 ^ t.depth := by
    induction t with
    | leaf => simp [Tree.ids, Tree.nodes, Tree.depth]
    | relay s ih =>
      simp only [Tree.ids, Tree.nodes, Tree.depth, Nat.pow_succ]
      omega
    | branch s u ihs ihu =>
      have a := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_left s.depth u.depth)
      have b := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right s.depth u.depth)
      simp only [Tree.ids, List.length_append, Tree.nodes, Tree.depth, Nat.pow_succ]
      omega
  refine ⟨scan t.ids, ?_, ?_⟩
  · intro f
    rw [Bool.eq_iff_iff, scan_answer, verdict_all]
  · intro f
    have h := scan_bound t.ids f
    omega

def clear : Facts := fun _ => true

theorem clear_positive (t : Tree) : t.verdict clear = true :=
  (verdict_all t clear).mpr (fun _ _ => rfl)

/-- The lower bound holds on one particular input. A matching editor
    uses at most that many queries on *every* input. -/
def ExactCost (t : Tree) (n : Nat) : Prop :=
  (∀ e : Editor, e.correct t → n ≤ e.cost clear) ∧
  (∃ e : Editor, e.correct t ∧ ∀ f, e.cost f ≤ n)

/-- A list enumerating the distinct leaf IDs witnesses the exact minimax cost. -/
theorem exact_of_enumeration (t : Tree) (xs : List Nat) (nd : xs.Nodup)
    (covers : ∀ i, i ∈ xs ↔ i ∈ t.ids) : ExactCost t xs.length := by
  constructor
  · intro e hc
    apply count_distinct nd
    intro i hi
    exact must_read hc (clear_positive t) ((covers i).mp hi)
  · refine ⟨scan xs, ?_, scan_bound xs⟩
    intro f
    rw [Bool.eq_iff_iff, scan_answer, verdict_all]
    simp only [covers]

/-- A full binary tree, with consecutive, distinct leaf IDs starting at k. -/
def full : Nat → Nat → Tree
  | 0, k => .leaf k
  | d+1, k => .branch (full d k) (full d (k + 2 ^ d))

theorem full_ids (d k : Nat) : (full d k).ids = List.range' k (2 ^ d) := by
  induction d generalizing k with
  | zero => simp [full, Tree.ids]
  | succ d ih =>
    rw [full, Tree.ids, ih, ih, List.range'_append_1, Nat.pow_succ, Nat.mul_two]

theorem full_shape (d k : Nat) :
    (full d k).depth = d ∧ (full d k).nodes + 1 = 2 ^ (d + 1) := by
  induction d generalizing k with
  | zero => simp [full, Tree.depth, Tree.nodes]
  | succ d ih =>
    obtain ⟨dl, nl⟩ := ih k
    obtain ⟨dr, nr⟩ := ih (k + 2 ^ d)
    simp only [full, Tree.depth, Tree.nodes, dl, dr, Nat.max_self]
    rw [Nat.pow_succ 2 (d+1), Nat.mul_two]
    exact ⟨trivial, by omega⟩

theorem full_cost (d k : Nat) : ExactCost (full d k) (2 ^ d) := by
  have h := exact_of_enumeration (full d k) (List.range' k (2 ^ d))
    (List.nodup_range' 1) (by intro i; rw [full_ids])
  simpa using h

/-- The exponential in depth is only linear in explicit tree size. -/
theorem full_scaling (d : Nat) :
    ∃ q, ExactCost (full d 0) q ∧ q = 2 ^ d ∧ 2 * q = (full d 0).nodes + 1 := by
  refine ⟨2 ^ d, full_cost d 0, rfl, ?_⟩
  rw [(full_shape d 0).2, Nat.pow_succ, Nat.mul_comm]

/-- All vertices remain connected, but only one carries an independent fact. -/
def chain : Nat → Tree
  | 0 => .leaf 0
  | n+1 => .relay (chain n)

theorem chain_scaling (n : Nat) :
    (chain n).nodes = n + 1 ∧ (chain n).depth = n ∧ ExactCost (chain n) 1 := by
  have shape : (chain n).nodes = n + 1 ∧ (chain n).depth = n ∧
      (chain n).ids = [0] := by
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih => simp [chain, Tree.nodes, Tree.depth, Tree.ids, ih.1, ih.2.1, ih.2.2]
  exact ⟨shape.1, shape.2.1,
    exact_of_enumeration (chain n) [0] (by simp) (by intro i; rw [shape.2.2])⟩

/-- Observation costs with an explicit read interface. The editor sees only
    `view f`. Correctness is still defined by the original tree on `f`. -/
def ExactViewCost (t : Tree) (view : Facts → Facts) (q : Nat) : Prop :=
  (∀ e : Editor, (∀ f, e.answer (view f) = t.verdict f) →
    q ≤ e.cost (view clear)) ∧
  (∃ e : Editor, (∀ f, e.answer (view f) = t.verdict f) ∧
    ∀ f, e.cost (view f) ≤ q)

/-- Only IDs below m are present. A query outside that set always returns
    false and therefore supplies no information about the input. -/
def bounded (m : Nat) (f : Facts) : Facts := fun i => if i < m then f i else false

/-- The repository holds 2^d relevant facts and p arbitrary disconnected
    facts. Even an editor specialized to this particular size bound cannot
    beat the bound on the active tree. -/
theorem padded_scaling (d p : Nat) :
    ExactViewCost (full d 0) (bounded (2 ^ d + p)) (2 ^ d) := by
  let m := 2 ^ d + p
  have same (f : Facts) :
      (full d 0).verdict (bounded m f) = (full d 0).verdict f := by
    rw [Bool.eq_iff_iff, verdict_all, verdict_all, full_ids, ← List.range_eq_range']
    have h (i : Nat) (hi : i ∈ List.range (2 ^ d)) : bounded m f i = f i :=
      if_pos (Nat.lt_of_lt_of_le (List.mem_range.mp hi) (Nat.le_add_right _ _))
    exact ⟨fun a i hi => h i hi ▸ a i hi, fun a i hi => (h i hi).symm ▸ a i hi⟩
  constructor
  · intro e hc
    have covers : List.range (2 ^ d) ⊆ e.trace (bounded m clear) := by
      intro i hi
      apply Classical.byContradiction
      intro omitted
      let g : Facts := fun j => if j = i then false else true
      have agree : ∀ j ∈ e.trace (bounded m clear),
          bounded m clear j = bounded m g j := by
        intro j hj
        have ne : j ≠ i := fun h => omitted (h ▸ hj)
        simp [bounded, clear, g, ne]
      have hg : (full d 0).verdict g = true := by
        rw [← hc g, ← indistinguishable e (bounded m clear) (bounded m g) agree,
          hc, clear_positive]
      have mem : i ∈ (full d 0).ids := by
        rw [full_ids, ← List.range_eq_range']
        exact hi
      have : g i = true := (verdict_all _ _).mp hg i mem
      simp [g] at this
    have lower := count_distinct List.nodup_range covers
    rw [List.length_range] at lower
    exact lower
  · obtain ⟨e, hc, ub⟩ := (full_cost d 0).2
    exact ⟨e, fun f => (hc _).trans (same f), fun _ => ub _⟩

/-- The stored contract at index i is exact for a disjoint block of 2^s
    consumers. Its construction and upkeep are outside the read cost. -/
def contracts (s : Nat) (f : Facts) : Facts :=
  fun i => (full s (i * 2 ^ s)).verdict f

theorem contracts_correct (r s k : Nat) (f : Facts) :
    (full r k).verdict (contracts s f) = (full (r+s) (k * 2 ^ s)).verdict f := by
  induction r generalizing k with
  | zero => simp [full, Tree.verdict, contracts]
  | succ r ih =>
    rw [Nat.succ_add, full, full, Tree.verdict, Tree.verdict, ih, ih,
      Nat.add_mul, Nat.pow_add]

/-- Every assignment of contract values is realizable. Replicate each
    requested bit over its entire block. -/
theorem contracts_onto (s : Nat) (g : Facts) :
    ∃ f, contracts s f = g := by
  let f : Facts := fun i => g (i / 2 ^ s)
  refine ⟨f, ?_⟩
  funext i
  unfold contracts
  rw [Bool.eq_iff_iff, verdict_all, full_ids]
  have pos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have block (j : Nat) (hj : j < 2 ^ s) : f (i * 2 ^ s + j) = g i := by
    unfold f
    rw [Nat.mul_comm i, Nat.mul_add_div pos, Nat.div_eq_of_lt hj, Nat.add_zero]
  constructor
  · intro h
    rw [← block 0 pos]
    exact h _ (List.mem_range'.mpr ⟨0, pos, by simp⟩)
  · intro h j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_range'.mp hj
    rw [Nat.one_mul, block a ha, h]

/-- An exact contract cuts query cost by a factor of 2^s. The lower bound
    concerns access through the contract interface only. -/
theorem contract_scaling (r s : Nat) :
    ExactViewCost (full (r+s) 0) (contracts s) (2 ^ r) := by
  have same (f : Facts) :
      (full r 0).verdict (contracts s f) = (full (r+s) 0).verdict f := by
    simpa using contracts_correct r s 0 f
  constructor
  · intro e hc
    have on_all : e.correct (full r 0) := by
      intro g
      obtain ⟨f, rfl⟩ := contracts_onto s g
      exact (hc f).trans (same f).symm
    have clean : contracts s clear = clear := funext (fun _ => clear_positive _)
    rw [clean]
    exact (full_cost r 0).1 e on_all
  · obtain ⟨e, hc, ub⟩ := (full_cost r 0).2
    exact ⟨e, fun f => (hc _).trans (same f), fun _ => ub _⟩

end DependencyGraph
