import Std

/-!
# Three exact costs for a hidden active file

Every file holds one of q values. Every assignment is possible. Only one
index is active, independently of the contents. Each file read returns the
value at its chosen index. Each submission guesses an index and value. Only
an accepted submission stops the run. Both operations cost one unit.

When a failed submission names the active file, the editor can use the reply
to decide where to read next. Requiring reads before the first submission
removes that option. Blind rejection removes the name but allows reads at
any time. Correctness and cost constraints apply only to reachable paths.
All lower bounds use fixed worlds, with no changes between operations.
-/
namespace Switch

abbrev Pair (m q : Nat) := Fin m × Fin q
abbrev Files (m q : Nat) := Fin m → Fin q

inductive Plan (m q : Nat) where
  | stop
  | read (j : Fin m) (k : Fin q → Plan m q)
  | push (p : Pair m q) (k : Option (Fin m) → Plan m q)

inductive Mode where
  | adaptive
  | staged
  | blind
  | closed
  deriving DecidableEq

def after : Mode → Mode
  | .staged => .closed
  | r => r

variable {m q : Nat}

def feedback (r : Mode) (i : Fin m) : Option (Fin m) :=
  if r = .blind then none else some i

def Wins (r : Mode) (i : Fin m) (x : Files m q) : Plan m q → Nat → Prop
  | .stop, _ => False
  | .read j k, b => r ≠ .closed ∧ 0 < b ∧ Wins r i x (k (x j)) (b-1)
  | .push p k, b => 0 < b ∧
      (p ≠ (i,x i) → Wins (after r) i x (k (feedback r i)) (b-1))

def Solves (r : Mode) (T : Plan m q) (b : Nat) : Prop :=
  ∀ i x, Wins r i x T b

def Fits (m q : Nat) (r : Mode) (b : Nat) : Prop :=
  ∃ T : Plan m q, Solves r T b

theorem positive {r : Mode} {i : Fin m} {x : Files m q} {t : Plan m q} {b : Nat}
    (h : Wins r i x t b) : 0 < b := by
  cases t with
  | stop => exact False.elim h
  | read => exact h.2.1
  | push => exact h.1

theorem all_mem {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have h : i.val < (List.finRange n).length := by simp
  have z := List.getElem_mem h
  rw [List.getElem_finRange] at z
  exact z

theorem all_nd (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij eq
  rw [List.getElem_finRange, List.getElem_finRange] at eq
  exact (Nat.ne_of_lt hij) (congrArg Fin.val eq)

theorem distinct_length {A : Type} [BEq A] [LawfulBEq A] (l : List A) (nd : l.Nodup)
    (w : List A) (covers : ∀ i ∈ l, i ∈ w) : l.length ≤ w.length := by
  induction l generalizing w with
  | nil => simp
  | cons j l ih =>
    have jmem := covers j (by simp)
    obtain ⟨jh,nd'⟩ := List.nodup_cons.mp nd
    have cost := ih nd' (w.erase j) (by
      intro i h
      have ne : i ≠ j := by intro e; subst i; contradiction
      exact (List.mem_erase_of_ne ne).mpr (covers i (by simp [h])))
    rw [List.length_erase_of_mem jmem] at cost
    have := List.length_pos_of_mem jmem
    simp only [List.length_cons]
    omega

theorem other (hm : 2 ≤ m) (j : Fin m) : ∃ i : Fin m, j ≠ i := by
  by_cases e : j.val = 0
  · exact ⟨⟨1,by omega⟩,fun t => by have v : j.val = 1 := congrArg Fin.val t; omega⟩
  · exact ⟨⟨0,by omega⟩,fun t => e (congrArg Fin.val t)⟩

/-- Each possible winner p has its own fixed file map. -/
def fixture (defaultValue : Fin q) (p : Pair m q) : Files m q :=
  fun j => if j = p.1 then p.2 else defaultValue

@[simp] theorem same (v : Fin q) (p : Pair m q) : fixture v p p.1 = p.2 := by
  simp [fixture]

theorem residual {A : Type} [BEq A] [LawfulBEq A] {l : List A} {a : A}
    (_nd : l.Nodup) {b : Nat} (pos : 0 < b) (h : (l.erase a).length ≤ b - 1) :
    l.length ≤ b := by
  rw [List.length_erase] at h
  split at h <;> omega

/-- If all rejected replies are the same, and reading a file has a default
answer except on at most one candidate, each operation can be forced to
eliminate at most one candidate. Closed mode has no read obligations. -/
theorem packed (r : Mode) (mode : r = .blind ∨ r = .closed) (v : Fin q)
    (l : List (Pair m q)) (nd : l.Nodup)
    (reply : Option (Fin m)) (common : ∀ p ∈ l, feedback r p.1 = reply)
    (sparse : r ≠ .closed → ∀ j, ∃ w : Pair m q,
      ∀ p ∈ l, p ≠ w → fixture v p j = v)
    (t : Plan m q) (b : Nat)
    (ok : ∀ p ∈ l, Wins r p.1 (fixture v p) t b) : l.length ≤ b := by
  induction t generalizing l b with
  | stop =>
    have e : l = [] := List.eq_nil_iff_forall_not_mem.mpr (fun p hp => ok p hp)
    simp [e]
  | read j k ih =>
    by_cases h : l = []
    · simp [h]
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil l h
    obtain ⟨openMode,pos,_⟩ := ok p hp
    obtain ⟨w,hw⟩ := sparse openMode j
    apply residual nd pos (a := w)
    refine ih v (l.erase w) (nd.erase w) (fun p hp => common p (List.mem_of_mem_erase hp)) ?_ (b-1) ?_
    · intro ne j
      obtain ⟨z,hz⟩ := sparse ne j
      exact ⟨z,fun p hp => hz p (List.mem_of_mem_erase hp)⟩
    · intro u hu
      have uu := List.mem_of_mem_erase hu
      have nw : u ≠ w := by intro e; subst u; exact nd.not_mem_erase hu
      have a := (ok u uu).2.2
      rwa [hw u uu nw] at a
  | push w k ih =>
    by_cases h : l = []
    · simp [h]
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil l h
    apply residual nd (positive (ok p hp)) (a := w)
    refine ih reply (l.erase w) (nd.erase w) (fun u hu => common u (List.mem_of_mem_erase hu)) ?_ (b-1) ?_
    · intro ne j
      obtain ⟨z,hz⟩ := sparse ne j
      exact ⟨z,fun u hu => hz u (List.mem_of_mem_erase hu)⟩
    · intro u hu
      have uu := List.mem_of_mem_erase hu
      have nw : w ≠ u := by intro e; subst w; exact nd.not_mem_erase hu
      have a := (ok u uu).2 (by simpa using nw)
      have rfix : after r = r := by rcases mode with h|h <;> rw [h] <;> rfl
      rwa [common u uu, rfix] at a


/-- With no more reads, all q values of the active file have to be tried. -/
theorem unknown (i : Fin m) (v : Fin q) (T : Plan m q) (b : Nat)
    (h : ∀ w, Wins .closed i (fixture v (i,w)) T b) : q ≤ b := by
  have h' := packed .closed (.inr rfl) v ((List.finRange q).map (fun w => (i,w)))
    (by
      unfold List.Nodup
      rw [List.pairwise_map]
      simpa using all_nd q)
    (some i) (by
      intro p hp
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
      rfl)
    (fun hc => False.elim (hc rfl))
    T b (by
      intro p hp
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
      exact h w)
  simpa using h'

/-- Reads before the first submission may depend on earlier read results.
Follow a path of default answers. A missing file forces q guesses, whereas
reading every file still leaves the index unknown. -/
theorem prefix_bound (hm : 2 ≤ m) (v : Fin q) (T : Plan m q) (b : Nat)
    (seen : List (Fin m))
    (ok : ∀ i x, (∀ j ∈ seen, x j = v) → Wins .staged i x T b) :
    min (m+2) (q+1) ≤ seen.length + b := by
  have init : Fin m := ⟨0,by omega⟩
  induction T generalizing b seen with
  | stop => exact False.elim (ok init (fun _ => v) (by simp))
  | read j k ih =>
    have paid := positive (ok init (fun _ => v) (by simp))
    have z := ih v (b-1) (j::seen) (by
      intro i x hx
      have a := (ok i x (fun u hu => hx u (List.mem_cons_of_mem j hu))).2.2
      rwa [hx j (by simp)] at a)
    rw [List.length_cons] at z
    omega
  | push p k _ =>
    obtain ⟨i,ne⟩ := other hm p.1
    have paid := positive (ok i (fun _ => v) (by simp))
    have miss : ∀ x : Files m q, p ≠ (i,x i) := fun _ e => ne (congrArg Prod.fst e)
    by_cases h0 : seen = []
    · have need := unknown i v (k (some i)) (b-1) (by
        intro w
        exact (ok i (fixture v (i,w)) (by simp [h0])).2 (miss _))
      omega
    by_cases ha : ∀ j, j ∈ seen
    · have long := distinct_length (List.finRange m) (all_nd m) seen (fun j _ => ha j)
      rw [List.length_finRange] at long
      have last := positive ((ok i (fun _ => v) (by simp)).2 (miss (fun _ => v)))
      omega
    · obtain ⟨u,hu⟩ := Classical.not_forall.mp ha
      have need := unknown u v (.push p k) b (by
        intro w
        have e : ∀ j ∈ seen, fixture v (u,w) j = v := by
          intro j hj
          have ne' : j ≠ u := by intro he; subst j; contradiction
          simp [fixture,ne']
        exact (ok u (fixture v (u,w)) e))
      have n : 0 < seen.length := by obtain ⟨u,hmem⟩ := List.exists_mem_of_ne_nil seen h0; exact List.length_pos_of_mem hmem
      omega

theorem staged_lower (hm : 2 ≤ m) (hq : 2 ≤ q) {b : Nat}
    (sol : Fits m q .staged b) : min (m+2) (q+1) ≤ b := by
  obtain ⟨t,h⟩ := sol
  simpa using prefix_bound hm (⟨0,by omega⟩ : Fin q) t b [] (fun i x _ => h i x)

def zerosOn (indices : List (Fin m)) (a b : Fin q) : List (Pair m q) :=
  indices.flatMap (fun i => [(i,a), (i,b)])

theorem pattern (xs : List (Fin m)) (a b : Fin q) (p : Pair m q) :
    p ∈ zerosOn xs a b ↔ p.1 ∈ xs ∧ (p.2 = a ∨ p.2 = b) := by
  rcases p with ⟨i,w⟩
  simp [zerosOn,List.mem_flatMap]
  constructor
  · rintro ⟨j,hj,⟨e,h⟩|⟨e,h⟩⟩
    · exact ⟨e.symm ▸ hj,.inl h⟩
    · exact ⟨e.symm ▸ hj,.inr h⟩
  · rintro ⟨hi,h|h⟩
    · exact ⟨i,hi,.inl ⟨rfl,h⟩⟩
    · exact ⟨i,hi,.inr ⟨rfl,h⟩⟩

theorem distinct_pairs (xs : List (Fin m)) (nd : xs.Nodup)
    (a b : Fin q) (ne : a ≠ b) : (zerosOn xs a b).Nodup := by
  induction xs with
  | nil => simp [zerosOn]
  | cons i xs ih =>
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp nd
    change ((i,a)::(i,b)::zerosOn xs a b).Nodup
    simp [List.nodup_cons,pattern,hna,ne,ih hnd]

theorem pattern_len (xs : List (Fin m)) (a b : Fin q) : (zerosOn xs a b).length = 2 * xs.length := by
  induction xs with
  | nil => simp [zerosOn]
  | cons i xs ih =>
    change ((i,a)::(i,b)::zerosOn xs a b).length = _
    simp only [List.length_cons]
    omega

/-- Two worlds per index. Values are either all zero, or nonzero only in
the active file. Every default read or blind rejection loses at most one. -/
theorem blind_lower (hq : 2 ≤ q) {b : Nat} (h : Fits m q .blind b) : 2*m ≤ b := by
  obtain ⟨t,ok⟩ := h
  let z : Fin q := ⟨0,by omega⟩
  let w : Fin q := ⟨1,by omega⟩
  have zne : z ≠ w := by intro e; have bad : 0 = 1 := congrArg Fin.val e; omega
  have e := packed .blind (.inl rfl) z (zerosOn (List.finRange m) z w)
    (distinct_pairs _ (all_nd m) z w zne) none (fun _ _ => rfl)
    (by
      intro _ j
      refine ⟨(j,w),?_⟩
      rintro ⟨i,u⟩ h' ne
      have cases' : u = z ∨ u = w := ((pattern _ _ _ _).mp h').2
      by_cases je : j = i
      · subst j
        have un : u ≠ w := by intro e; subst u; contradiction
        simp [fixture, cases'.resolve_right un]
      · simp [fixture,je])
    t b (fun p _ => ok p.1 (fixture z p))
  simpa [pattern_len] using e


theorem last_move {t : Plan m q} {i : Fin m} {x : Files m q}
    {r : Mode} {b : Nat} (le : b ≤ 1) (w : Wins r i x t b) :
    ∃ k, t = .push (i,x i) k := by
  cases t with
  | stop => exact False.elim w
  | read =>
    have a := positive w.2.2
    omega
  | push p k =>
    by_cases eq : p = (i,x i)
    · exact ⟨k,by rw [eq]⟩
    have a := positive (w.2 eq)
    omega

theorem not_one_left {t : Plan m q} {i : Fin m} {x y : Files m q}
    {r : Mode} {b : Nat} (ne : x i ≠ y i) (a : Wins r i x t b) (u : Wins r i y t b) :
    2 ≤ b := by
  by_cases h : b ≤ 1
  · obtain ⟨k,e⟩ := last_move h a
    obtain ⟨l,d⟩ := last_move h u
    have bad := e.symm.trans d
    simp [ne] at bad
  omega

theorem adaptive_lower (hm : 2 ≤ m) (hq : 2 ≤ q) {b : Nat}
    (h : Fits m q .adaptive b) : 3 ≤ b := by
  obtain ⟨t,ok⟩ := h
  let z : Fin q := ⟨0,by omega⟩
  let w : Fin q := ⟨1,by omega⟩
  have zne : z ≠ w := by intro e; have bad : 0 = 1 := congrArg Fin.val e; omega
  cases t with
  | stop => exact False.elim (ok ⟨0,by omega⟩ (fun _ => z))
  | read j k =>
    obtain ⟨i,ne⟩ := other hm j
    let x : Files m q := fun _ => z
    let y : Files m q := fixture z (i,w)
    have diff : x i ≠ y i := by simp [x,y,fixture,zne]
    have sameval : y j = x j := by simp [x,y,fixture,ne]
    have hw := (ok i y).2.2
    rw [sameval] at hw
    have := not_one_left diff (ok i x).2.2 hw
    omega
  | push p k =>
    obtain ⟨i,ne⟩ := other hm p.1
    have a := (ok i (fun _ => z)).2 (fun e => ne (congrArg Prod.fst e))
    have a' := (ok i (fun _ => w)).2 (fun e => ne (congrArg Prod.fst e))
    have := not_one_left (x := fun _ => z) (y := fun _ => w) (i := i) zne a a'
    omega

def probeThenRead (p : Pair m q) : Plan m q :=
  .push p fun
    | none => .stop
    | some i => .read i fun v => .push (i,v) fun _ => .stop

theorem adaptive_iff (hm : 2 ≤ m) (hq : 2 ≤ q) (b : Nat) :
    Fits m q .adaptive b ↔ 3 ≤ b := by
  refine ⟨adaptive_lower hm hq,fun h =>
    ⟨probeThenRead (⟨0,by omega⟩,⟨0,by omega⟩),?_⟩⟩
  intro i x
  simp [probeThenRead,Wins,feedback,after]
  omega

def linear : List (Fin m) → Plan m q
  | [] => .stop
  | j::js => .read j fun v => .push (j,v) fun _ => linear js

theorem linear_wins (l : List (Fin m)) (i : Fin m) (hi : i ∈ l)
    (x : Files m q) (b : Nat) (h : 2*l.length ≤ b) : Wins .blind i x (linear l) b := by
  induction l generalizing b with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.length_cons] at h
    refine ⟨by decide,by omega,by omega,fun ne => ?_⟩
    have no : i ≠ j := by intro e; subst i; exact ne rfl
    exact ih ((List.mem_cons.mp hi).resolve_left no) _ (by omega)

theorem blind_iff (hq : 2 ≤ q) (b : Nat) : Fits m q .blind b ↔ 2*m ≤ b := by
  refine ⟨blind_lower hq,fun h => ⟨linear (List.finRange m),?_⟩⟩
  intro i x
  exact linear_wins _ i (all_mem i) x b (by simpa using h)


def enumerate (i : Fin m) : List (Fin q) → Plan m q
  | [] => .stop
  | w :: ws => .push (i,w) fun _ => enumerate i ws

theorem enumerate_wins (i : Fin m) (x : Files m q) (ws : List (Fin q))
    (mem : x i ∈ ws) (b : Nat) (h : ws.length ≤ b) :
    Wins .closed i x (enumerate i ws) b := by
  induction ws generalizing b with
  | nil => simp at mem
  | cons v ws ih =>
    rw [List.length_cons] at h
    refine ⟨by omega,fun ne => ?_⟩
    exact ih ((List.mem_cons.mp mem).resolve_left (by intro e; exact ne (by rw [e]))) _
      (by omega)

def probeThenScan (p : Pair m q) : Plan m q :=
  .push p fun
    | none => .stop
    | some i => enumerate i (List.finRange q)

theorem scan_bound (p : Pair m q) (b : Nat) (h : q+1 ≤ b) :
    Solves .staged (probeThenScan p) b := by
  intro i x
  refine ⟨by omega,fun _ => ?_⟩
  exact enumerate_wins i x _ (all_mem _) _ (by simp; omega)

def gather (p : Pair m q) : List (Fin m) → Files m q → Plan m q
  | [], a => .push p fun
    | none => .stop
    | some i => .push (i,a i) fun _ => .stop
  | j::js, a => .read j fun v => gather p js (fun i => if i = j then v else a i)

theorem gather_wins (p : Pair m q) (l : List (Fin m)) (i : Fin m) (x a : Files m q)
    (ok : i ∈ l ∨ a i = x i) (b : Nat) (h : l.length+2 ≤ b) :
    Wins .staged i x (gather p l a) b := by
  induction l generalizing a b with
  | nil =>
    simp at ok
    simp [gather, Wins, feedback, after, ok]
    simp at h
    omega
  | cons j js ih =>
    rw [List.length_cons] at h
    refine ⟨by decide,by omega,?_⟩
    apply ih _ _ _ (by omega)
    by_cases ij : i = j
    · exact .inr (by simp [ij])
    simp [ij] at ok ⊢
    exact ok

theorem gather_bound (p : Pair m q) (b : Nat) (h : m+2 ≤ b) :
    Solves .staged (gather p (List.finRange m) (fun _ => p.2)) b := by
  intro i x
  exact gather_wins p _ i x _ (.inl (all_mem i)) b (by simpa using h)

theorem staged_iff (hm : 2 ≤ m) (hq : 2 ≤ q) (b : Nat) :
    Fits m q .staged b ↔ min (m+2) (q+1) ≤ b := by
  refine ⟨staged_lower hm hq,fun h => ?_⟩
  let p : Pair m q := (⟨0,by omega⟩,⟨0,by omega⟩)
  by_cases g : m+2 ≤ b
  · exact ⟨_,gather_bound p b g⟩
  exact ⟨_,scan_bound p b (by omega)⟩

/-- A growing separation on the very same worlds. -/
theorem separation (hm : 2 ≤ m) (b : Nat) :
    (Fits m (m+1) .adaptive b ↔ 3 ≤ b) ∧
    (Fits m (m+1) .staged b ↔ m+2 ≤ b) ∧
    (Fits m (m+1) .blind b ↔ 2*m ≤ b) := by
  have hq : 2 ≤ m+1 := by omega
  refine ⟨adaptive_iff hm hq b, ?_, blind_iff hq b⟩
  rw [staged_iff hm hq b]
  omega

end Switch

