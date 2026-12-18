import Std

/-!
# A weighted mean lower bound with one fail-fast message

Take a fixed-order validator. A wrong submission reports the first block at
which it differs from the fixed target. The lower bound holds for *any* finite
weighted support, including correlated targets. Pairing adjacent targets
charges a concrete failure to one of the two executions. The pairs can be
charged without duplication.

Use integer weights and divide `weighted_lower` by twice the total weight
to get the mean number of failures. Add one for the successful submission.
The bound also holds against adversarial single-block feedback, as the
fixed-order validator is an allowed adversary.
-/

namespace Mean

open scoped Classical
noncomputable section
variable {ι : Type} {A : ι → Type}

abbrev Target (A : ι → Type) := (i : ι) → A i

def adjacent (x y : Target A) : Prop :=
  ∃ i, x i ≠ y i ∧ ∀ j, i ≠ j → x j = y j

theorem adjacent_symm {x y : Target A} (h : adjacent x y) : adjacent y x := by
  obtain ⟨i, ne, same⟩ := h
  exact ⟨i, Ne.symm ne, fun j hj => (same j hj).symm⟩

/-- Record the neighboring target obtained by replacing the reported block
of the true target x by its rejected proposed value. This is analysis data
only. The strategy sees just the reported index. -/
def record (x q : Target A) (i : ι) : Target A :=
  fun j => if i = j then q j else x j

def first (x q : Target A) : List ι → Option ι
  | [] => none
  | i :: is => if x i = q i then first x q is else some i

theorem silent (x : Target A) (idx : List ι) : first x x idx = none := by
  induction idx <;> simp_all [first]

theorem recorded {x q : Target A} {idx : List ι} {i : ι}
    (h : first x q idx = some i) : adjacent x (record x q i) := by
  have bad : x i ≠ q i := by
    induction idx with
    | nil => contradiction
    | cons j js ih =>
      rw [first] at h
      split at h
      · exact ih h
      · cases h; assumption
  exact ⟨i, by simpa [record] using bad, fun j hj => by simp [record,hj]⟩

/-- The first time two adjacent targets return different messages, one
execution records the other. -/
theorem fork (x y q : Target A) (idx : List ι) (h : adjacent x y)
    (ne : first x q idx ≠ first y q idx) :
    (∃ i, first x q idx = some i ∧ record x q i = y) ∨
    (∃ i, first y q idx = some i ∧ record y q i = x) := by
  obtain ⟨i, diff, same⟩ := h
  induction idx with
  | nil => exact False.elim (ne rfl)
  | cons j js ih =>
    rw [first, first] at ne ⊢
    by_cases e : i = j
    · subst j
      by_cases hx : x i = q i
      · have hy : y i ≠ q i := fun he => diff (hx.trans he.symm)
        refine .inr ⟨i, if_neg hy, ?_⟩
        funext j
        by_cases hj : i = j
        · subst j; simp [record,hx]
        · simp [record,hj,same j hj]
      · by_cases hy : y i = q i
        · refine .inl ⟨i, if_neg hx, ?_⟩
          funext j
          by_cases hj : i = j
          · subst j; simp [record,hy]
          · simp [record,hj,same j hj]
        · simp [hx,hy] at ne
    · by_cases hy : y j = q j
      · have hx := (same j e).trans hy
        simp only [hx, hy, ↓reduceIte] at ne ⊢
        exact ih ne
      · have hx : x j ≠ q j := fun hq => hy ((same j e).symm.trans hq)
        simp [hx,hy] at ne

inductive Plan (A : ι → Type) where
  | stop
  | submit (q : Target A) (next : ι → Plan A)

/-- A successful execution has one recorded neighbor per failure and
one final paid correct submission. -/
inductive Run (idx : List ι) : Plan A → Target A → List (Target A) → Prop where
  | success (x : Target A) (next) : Run idx (.submit x next) x []
  | fail {q next x i tr} (wrong : first x q idx = some i)
      (later : Run idx (next i) x tr) :
      Run idx (.submit q next) x (record x q i :: tr)

theorem trace_neighbor {idx : List ι} {P : Plan A} {x : Target A} {tr}
    (h : Run idx P x tr) {y : Target A} (hy : y ∈ tr) : adjacent x y := by
  induction h with
  | success => contradiction
  | fail wrong later ih =>
    rcases List.mem_cons.mp hy with e | hm
    · subst y; exact recorded wrong
    · exact ih hm

theorem pair_witness (idx : List ι) (P : Plan A) (x y : Target A)
    (adj : adjacent x y) {xs ys} (hx : Run idx P x xs) (hy : Run idx P y ys) :
    y ∈ xs ∨ x ∈ ys := by
  induction P generalizing xs ys with
  | stop => cases hx
  | submit q next ih =>
    by_cases eq : first x q idx = first y q idx
    · cases hx with
      | success =>
        cases hy with
        | success =>
          obtain ⟨i, hi, _⟩ := adj
          exact False.elim (hi rfl)
        | fail bad _ => rw [silent, bad] at eq; contradiction
      | @fail _ _ _ i tr bad sub =>
        cases hy with
        | success => rw [bad, silent] at eq; contradiction
        | @fail _ _ _ j tr' bad' sub' =>
          rw [bad, bad'] at eq
          cases eq
          exact (ih i sub sub').imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · rcases fork x y q idx adj eq with ⟨i,hi,hrec⟩ | ⟨i,hi,hrec⟩
      · left
        cases hx with
        | success => rw [silent] at hi; contradiction
        | fail bad _ =>
          rw [bad] at hi; cases hi
          exact List.mem_cons.mpr (.inl hrec.symm)
      · right
        cases hy with
        | success => rw [silent] at hi; contradiction
        | fail bad _ =>
          rw [bad] at hi; cases hi
          exact List.mem_cons.mpr (.inl hrec.symm)

/-! ## Finite sums, with no external library dependency -/

variable {W : Type}

def addUp (ws : List W) (f : W → Nat) := (ws.map f).sum

theorem addUp_cons (x : W) (xs : List W) (f : W → Nat) :
    addUp (x::xs) f = f x + addUp xs f := rfl

theorem addUp_mono (ws : List W) (f g : W → Nat) (h : ∀ x ∈ ws, f x ≤ g x) :
    addUp ws f ≤ addUp ws g := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (.head _)) (ih fun y hy => h y (.tail x hy))

theorem addUp_add (ws : List W) (f g : W → Nat) :
    addUp ws (fun x => f x + g x) = addUp ws f + addUp ws g := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    rw [addUp_cons, addUp_cons, addUp_cons, ih]
    omega

theorem addUp_flip (xs ys : List W) (f : W → W → Nat) :
    addUp xs (fun x => addUp ys (f x)) =
    addUp ys (fun y => addUp xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = addUp ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons h t ih => rw [addUp_cons, ← ih]
  | cons x xs ih =>
    rw [addUp_cons, ih]
    simp only [addUp_cons, addUp_add]

def counted (ws tr : List W) (k : Nat) :=
  addUp ws (fun y => if y ∈ tr then k else 0)

theorem counted_cons {x : W} {xs : List W} (tr : List W) (k : Nat) (hn : x ∉ xs) :
    counted (x::xs) tr k =
      (if x ∈ tr then k else 0) + counted xs (tr.erase x) k := by
  unfold counted
  rw [addUp_cons]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  have ne : y ≠ x := by rintro rfl; contradiction
  simp only [List.mem_erase_of_ne ne]

theorem counted_le (ws tr : List W) (k : Nat) (nd : ws.Nodup) :
    counted ws tr k ≤ tr.length * k := by
  induction ws generalizing tr with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hn,hn'⟩ := List.nodup_cons.mp nd
    rw [counted_cons tr k hn]
    have h := ih (tr.erase x) hn'
    split
    next hm =>
      have e : tr.length = (tr.erase x).length + 1 := by
        rw [List.length_erase_of_mem hm]
        have := List.length_pos_of_mem hm
        omega
      rw [e,Nat.succ_mul]
      omega
    next hm =>
      rw [List.erase_of_not_mem hm] at h ⊢
      omega

theorem counted_ge (ws tr : List W) (k : Nat) (nd : ws.Nodup)
    (unique : tr.Nodup) (inside : tr ⊆ ws) :
    tr.length * k ≤ counted ws tr k := by
  induction ws generalizing tr with
  | nil =>
    cases tr with
    | nil => simp [counted,addUp]
    | cons x xs =>
      have : x ∈ ([] : List W) := inside (.head _)
      contradiction
  | cons x xs ih =>
    obtain ⟨hn,hn'⟩ := List.nodup_cons.mp nd
    rw [counted_cons tr k hn]
    have sub : tr.erase x ⊆ xs := by
      intro y hy
      obtain ⟨ne,hm⟩ := unique.mem_erase_iff.mp hy
      exact (List.mem_cons.mp (inside hm)).resolve_left ne
    have h := ih (tr.erase x) hn' (unique.erase x) sub
    split
    next hm =>
      have e : tr.length = (tr.erase x).length + 1 := by
        rw [List.length_erase_of_mem hm]
        have := List.length_pos_of_mem hm
        omega
      rw [e,Nat.succ_mul]
      omega
    next hm =>
      rw [List.erase_of_not_mem hm] at h ⊢
      omega

/-- Double-count both directed neighbor pairs to avoid division by two. -/
def edge (w : Target A → Nat) (x y : Target A) : Nat :=
  if adjacent x y then min (w x) (w y) else 0

def exposure (ws : List (Target A)) (w : Target A → Nat) :=
  addUp ws (fun x => addUp ws (edge w x))

def failures (ws : List (Target A)) (w : Target A → Nat)
    (tr : Target A → List (Target A)) :=
  addUp ws (fun x => (tr x).length * w x)

def assigned (tr : W → List W) (w : W → Nat) (x y : W) : Nat :=
  if y ∈ tr x then w x else 0

theorem assigned_twice (ws : List W) (tr : W → List W) (w : W → Nat) :
    addUp ws (fun x => addUp ws (fun y => assigned tr w x y + assigned tr w y x)) =
    2 * addUp ws (fun x => counted ws (tr x) (w x)) := by
  simp only [addUp_add]
  rw [← addUp_flip ws ws (assigned tr w), Nat.two_mul]
  rfl

/-- Twice the total weight of the failed submissions dominates the sum
of pairwise smaller prior weights over all directed Hamming-1 edges.
Targets may have arbitrary correlations. -/
theorem weighted_lower (idx : List ι) (P : Plan A)
    (ws : List (Target A)) (nd : ws.Nodup) (w : Target A → Nat)
    (tr : Target A → List (Target A)) (runs : ∀ x ∈ ws, Run idx P x (tr x)) :
    exposure ws w ≤ 2 * failures ws w tr := by
  calc
    _ ≤ addUp ws (fun x => addUp ws (fun y => assigned tr w x y + assigned tr w y x)) := by
      apply addUp_mono
      intro x hx
      apply addUp_mono
      intro y hy
      unfold edge
      split
      next h =>
        rcases pair_witness idx P x y h (runs x hx) (runs y hy) with hm | hm
        · unfold assigned; rw [if_pos hm]; omega
        · unfold assigned; rw [if_pos hm]; omega
      next => exact Nat.zero_le _
    _ = _ := assigned_twice ws tr w
    _ ≤ _ := Nat.mul_le_mul_left 2 (addUp_mono _ _ _ (fun x _ => counted_le ws (tr x) (w x) nd))

/-- A certificate of optimality. Never repeat a rejection on the same block
value, and every rejection must record a neighbor in the support that is at
least as likely as the current target. Break weight ties consistently. -/
def Sorted (ws : List (Target A)) (w : Target A → Nat)
    (tr : Target A → List (Target A)) :=
  ∀ x ∈ ws, (tr x).Nodup ∧
    ∀ y ∈ tr x, y ∈ ws ∧ w x ≤ w y ∧ x ∉ tr y

theorem weighted_exact (idx : List ι) (P : Plan A)
    (ws : List (Target A)) (nd : ws.Nodup) (w : Target A → Nat)
    (tr : Target A → List (Target A)) (runs : ∀ x ∈ ws, Run idx P x (tr x))
    (good : Sorted ws w tr) :
    exposure ws w = 2 * failures ws w tr := by
  apply Nat.le_antisymm (weighted_lower idx P ws nd w tr runs)
  calc
    _ ≤ 2 * addUp ws (fun x => counted ws (tr x) (w x)) := by
      apply Nat.mul_le_mul_left
      apply addUp_mono
      intro x hx
      obtain ⟨unique,incl⟩ := good x hx
      exact counted_ge ws (tr x) (w x) nd unique (fun _ hy => (incl _ hy).1)
    _ = _ := (assigned_twice ws tr w).symm
    _ ≤ _ := by
      apply addUp_mono
      intro x hx
      apply addUp_mono
      intro y hy
      unfold assigned edge
      by_cases e : y ∈ tr x
      · obtain ⟨_,hw,ne⟩ := (good x hx).2 y e
        rw [if_pos e, if_neg ne, if_pos (trace_neighbor (runs x hx) e)]
        omega
      · rw [if_neg e]
        by_cases e' : x ∈ tr y
        · obtain ⟨_,hw,_⟩ := (good y hy).2 x e'
          rw [if_pos e', if_pos (adjacent_symm (trace_neighbor (runs y hy) e'))]
          omega
        · rw [if_neg e']
          exact Nat.zero_le _

/-! ## Attainment by local rank-ordered search

Encode each block value by a natural-number rank starting at zero, lower
ranks being preferred. It suffices that replacing one block by any lower
rank stays in the support and weakly increases its weight. Every full product
with independently ordered marginal weights satisfies this condition. -/

abbrev Vector (ι : Type) := ι → Nat

def downward (ws : List (Vector ι)) (w : Vector ι → Nat) :=
  ∀ x ∈ ws, ∀ (q : Vector ι) (i : ι), q i < x i →
    record x q i ∈ ws ∧ w x ≤ w (record x q i)

def bump (q : Vector ι) (i : ι) : Vector ι :=
  fun j => if i = j then q j + 1 else q j

def scan (q : Vector ι) : Nat → Plan (fun _ : ι => Nat)
  | 0 => .stop
  | n+1 => .submit q fun i => scan (bump q i) n

def remaining (x q : Vector ι) (idx : List ι) :=
  addUp idx (fun i => x i - q i)

theorem dec (x q : Vector ι) (idx : List ι) (i : ι) (h : first x q idx = some i)
    (le : ∀ j, q j ≤ x j) :
    q i < x i ∧ remaining x (bump q i) idx < remaining x q idx := by
  induction idx with
  | nil => contradiction
  | cons j js ih =>
    rw [first] at h
    unfold remaining
    rw [addUp_cons, addUp_cons]
    split at h
    · obtain ⟨hlt, drop⟩ := ih h
      unfold remaining at drop
      have more : q j ≤ bump q i j := by unfold bump; split <;> omega
      exact ⟨hlt, by omega⟩
    · cases h
      rename_i ne
      have hn := le i
      have tail : remaining x (bump q i) js ≤ remaining x q js := by
        apply addUp_mono
        intro k _
        unfold bump
        split <;> omega
      unfold remaining at tail
      rw [show bump q i i = q i + 1 by simp [bump]]
      omega

theorem none_eq (x q : Vector ι) (idx : List ι) (h : first x q idx = none) :
    ∀ i ∈ idx, x i = q i := by
  induction idx with
  | nil => simp
  | cons i is ih =>
    rw [first] at h
    split at h
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · assumption
      · exact ih h j hm
    · contradiction

def OrderTrace (x q : Vector ι) (tr : List (Vector ι)) :=
  tr.Nodup ∧ ∀ y ∈ tr, (∀ j, q j ≤ y j) ∧
    ∃ (r : Vector ι) (i : ι), r i < x i ∧ y = record x r i

theorem scan_run (idx : List ι) (all : ∀ i, i ∈ idx) (x q : Vector ι) (n : Nat)
    (le : ∀ j, q j ≤ x j) (fuel : remaining x q idx < n) :
    ∃ tr, Run idx (scan q n) x tr ∧ OrderTrace x q tr := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    rw [scan]
    cases h : first x q idx with
    | none =>
      have same := funext (fun i => none_eq x q idx h i (all i))
      subst q
      exact ⟨[], .success _ _, by simp [OrderTrace]⟩
    | some i =>
      obtain ⟨lt,drop⟩ := dec x q idx i h le
      have more : ∀ j, q j ≤ bump q i j := by
        intro j; unfold bump; split <;> omega
      have le' : ∀ j, bump q i j ≤ x j := by
        intro j
        unfold bump
        split
        · subst j; exact lt
        · exact le j
      obtain ⟨tr,hr,nd,ht⟩ := ih (bump q i) le' (by omega)
      refine ⟨record x q i :: tr, .fail h hr, List.nodup_cons.mpr ⟨?_,nd⟩, ?_⟩
      · intro hm
        have := (ht _ hm).1 i
        simp [bump,record] at this
        omega
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hm
        · refine ⟨?_, q, i, lt, rfl⟩
          intro j; unfold record; split
          · exact Nat.le_refl _
          · exact le j
        · exact ⟨fun j => Nat.le_trans (more j) ((ht _ hm).1 j), (ht _ hm).2⟩

theorem record_le (x r : Vector ι) (i : ι) (lt : r i < x i) :
    ∀ j, record x r i j ≤ x j := by
  intro j
  unfold record
  split
  · subst j; omega
  · exact Nat.le_refl _

theorem scan_sorted (ws : List (Vector ι)) (w : Vector ι → Nat)
    (down : downward ws w) (tr : Vector ι → List (Vector ι))
    (order : ∀ x ∈ ws, OrderTrace x (fun _ => 0) (tr x)) :
    Sorted ws w tr := by
  intro x hx
  refine ⟨(order x hx).1, ?_⟩
  intro y hy
  obtain ⟨r,i,lt,rfl⟩ := ((order x hx).2 y hy).2
  obtain ⟨mem,le⟩ := down x hx r i lt
  refine ⟨mem, le, ?_⟩
  intro hm
  obtain ⟨r',j,lt',e⟩ := ((order _ mem).2 x hm).2
  have bound := record_le _ _ _ lt' i
  rw [← e] at bound
  simp [record] at bound
  omega

theorem addUp_ge (ws : List W) (f : W → Nat) (x : W) (hx : x ∈ ws) :
    f x ≤ addUp ws f := by
  induction ws with
  | nil => contradiction
  | cons y ys ih =>
    rw [addUp_cons]
    rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · have := ih hm
      omega

/-- Exact optimum on any coordinatewise downward-closed support with
monotone weights. `weighted_lower` supplies the converse for every policy. -/
theorem attainable (idx : List ι) (all : ∀ i, i ∈ idx)
    (ws : List (Vector ι)) (nd : ws.Nodup) (w : Vector ι → Nat)
    (down : downward ws w) :
    ∃ (P : Plan (fun _ : ι => Nat)) (tr : Vector ι → List (Vector ι)),
      (∀ x ∈ ws, Run idx P x (tr x)) ∧ exposure ws w = 2 * failures ws w tr := by
  let q : Vector ι := fun _ => 0
  let n := addUp ws (fun x => remaining x q idx) + 1
  have exists_trace (x : Vector ι) (hx : x ∈ ws) :
      ∃ tr, Run idx (scan q n) x tr ∧ OrderTrace x q tr :=
    scan_run idx all x q n (fun _ => Nat.zero_le _)
      (Nat.lt_succ_of_le (addUp_ge ws (fun x => remaining x q idx) x hx))
  let tr := fun x => if h : x ∈ ws then Classical.choose (exists_trace x h) else []
  have ok : ∀ x ∈ ws, Run idx (scan q n) x (tr x) ∧ OrderTrace x q (tr x) := by
    intro x hx
    simp only [tr, dif_pos hx]
    exact Classical.choose_spec (exists_trace x hx)
  have runs := fun x hx => (ok x hx).1
  exact ⟨scan q n, tr, runs, weighted_exact idx _ ws nd w tr runs
    (scan_sorted ws w down tr (fun x hx => (ok x hx).2))⟩

end
end Mean
