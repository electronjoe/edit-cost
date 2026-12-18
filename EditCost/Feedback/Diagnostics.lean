import Std

/-!
# One reported failure at a time

One submission specifies a whole patch. A successful submission terminates.
Otherwise an adversary names a single wrong coordinate and gives a message
allowed by that coordinate's local feedback channel. Truth is fixed throughout.

`direct_sum` combines independent coordinates whose local feedback has matching
upper and lower rank certificates. The local rank counts failed submissions.
The final successful submission is shared. No distributional assumptions are
needed. `mixed_iff` instantiates the certificates for coordinates where a
diagnostic either names the bad coordinate alone or also returns a correction.
Local values may be entire blocks of settings. `binary_blocks` uses blocks
with 2^w alternatives. The measured unit is whole patch submissions.
-/

namespace Diagnostics

/-- A rank certificate for a local feedback rule. For every proposed value,
a wrong value admits at least one legal message. Upper bounds may exploit the
best local guess. Lower bounds must tolerate every possible local proposal. -/
structure Channel where
  Value : Type
  Message : Type
  State : Type
  possible : State → Value → Prop
  reply : Value → Value → Message → Prop
  truthful : ∀ x q, (∃ d, reply x q d) ↔ x ≠ q
  rank : State → Nat
  pick : State → Value
  live : ∀ s, possible s (pick s)
  after : State → Message → State
  progress : ∀ s x d, possible s x → reply x (pick s) d →
    possible (after s d) x ∧ rank (after s d) < rank s
  resist : ∀ s q, 0 < rank s → ∃ d u, rank s ≤ rank u + 1 ∧
    ∀ x, possible u x → possible s x ∧ reply x q d

variable {ι : Type} {g : ι → Channel}

abbrev Patch (g : ι → Channel) := (i : ι) → (g i).Value
abbrev Box (g : ι → Channel) := (i : ι) → (g i).State

/-- Arbitrary adaptive decision tree with at most n whole submissions.
Only failures need continuations. At budget zero there is no free last guess. -/
inductive Plan (g : ι → Channel) : Nat → Type where
  | stop : Plan g 0
  | submit {n} (q : Patch g) (next : (i : ι) → (g i).Message → Plan g n) :
      Plan g (n+1)

/-- On a fixed target, every possible failure response must lead to a win. -/
def wins : {n : Nat} → Plan g n → Patch g → Prop
  | _, .stop, _ => False
  | _, .submit q next, x =>
    ∀ i d, (g i).reply (x i) (q i) d → wins (next i d) x

/-- No failure response is possible precisely at the correct whole patch. -/
theorem terminal_iff (x q : Patch g) :
    (∀ i d, ¬ (g i).reply (x i) (q i) d) ↔ x = q := by
  constructor
  · intro h
    funext i
    apply Classical.byContradiction
    intro ne
    obtain ⟨d, hd⟩ := ((g i).truthful _ _).mpr ne
    exact h i d hd
  · rintro rfl i d hd
    exact ((g i).truthful _ _).mp ⟨d, hd⟩ rfl

def inside (s : Box g) (x : Patch g) : Prop :=
  ∀ i, (g i).possible (s i) (x i)

def enough (s : Box g) (n : Nat) : Prop :=
  ∃ P : Plan g n, ∀ x, inside s x → wins P x

def total (idx : List ι) (s : Box g) : Nat :=
  (idx.map fun i => (g i).rank (s i)).sum

theorem positive_coordinate (idx : List ι) (s : Box g) (h : 0 < total idx s) :
    ∃ i, i ∈ idx ∧ 0 < (g i).rank (s i) := by
  induction idx with
  | nil => simp [total] at h
  | cons i is ih =>
    change 0 < (g i).rank (s i) + total is s at h
    by_cases hi : 0 < (g i).rank (s i)
    · exact ⟨i, .head _, hi⟩
    · obtain ⟨j, hj, hpos⟩ := ih (by omega)
      exact ⟨j, .tail _ hj, hpos⟩

section Updates
variable [DecidableEq ι]

def setAt (s : Box g) (i : ι) (u : (g i).State) : Box g :=
  fun j => if e : i = j then e ▸ u else s j

@[simp] theorem setAt_self (s : Box g) (i : ι) (u : (g i).State) :
    setAt s i u i = u := by simp [setAt]

theorem setAt_other (s : Box g) (i : ι) (u : (g i).State) (j : ι) (ne : i ≠ j) :
    setAt s i u j = s j := by simp [setAt, ne]

theorem total_update (idx : List ι) (nd : idx.Nodup) (s : Box g) (i : ι)
    (u : (g i).State) (hi : i ∈ idx) :
    total idx (setAt s i u) + (g i).rank (s i) = total idx s + (g i).rank u := by
  induction idx with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨hn, hnd⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons] at hi
    change (g j).rank (setAt s i u j) + total js (setAt s i u) + _ =
      (g j).rank (s j) + total js s + _
    by_cases h : i = j
    · subst j
      have same : total js (setAt s i u) = total js s :=
        congrArg List.sum (List.map_congr_left fun k hk => by
          rw [setAt_other _ _ _ k (by rintro rfl; contradiction)])
      rw [same, setAt_self]
      omega
    · rw [setAt_other s i u j h]
      have := ih hnd (hi.resolve_left h)
      omega

/-- Always propose each channel's local pick, updating the named channel only. -/
def strategy (s : Box g) : (n : Nat) → Plan g n
  | 0 => .stop
  | n+1 => .submit (fun i => (g i).pick (s i)) fun i d =>
      strategy (setAt s i ((g i).after (s i) d)) n

theorem strategy_wins (idx : List ι) (nd : idx.Nodup) (all : ∀ i, i ∈ idx)
    (s : Box g) (n : Nat) (budget : total idx s < n) (x : Patch g)
    (hx : inside s x) : wins (strategy s n) x := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [strategy, wins]
    intro i d hd
    obtain ⟨hu, less⟩ := (g i).progress (s i) (x i) d (hx i) hd
    apply ih
    · have := total_update idx nd s i ((g i).after (s i) d) (all i)
      omega
    · intro j
      by_cases e : i = j
      · subst j
        rw [setAt_self]
        exact hu
      · rw [setAt_other _ _ _ j e]
        exact hx j

end Updates

/-- Lower bound. For any proposal choose a positive-rank component and a
failure message preserving a nonempty product set of fixed possible worlds.
No hypothesis restricts the strategy to guessing inside that product set. -/
theorem necessary (idx : List ι) (nd : idx.Nodup) (s : Box g) (n : Nat)
    (h : enough s n) : total idx s < n := by
  classical
  induction n generalizing s with
  | zero =>
    obtain ⟨P, hP⟩ := h
    cases P
    exact False.elim (hP (fun i => (g i).pick (s i)) (fun i => (g i).live (s i)))
  | succ n ih =>
    by_cases hs : 0 < total idx s
    · obtain ⟨i, hi, pos⟩ := positive_coordinate idx s hs
      obtain ⟨P, hP⟩ := h
      cases P with
      | submit q next =>
        obtain ⟨d, u, hu, compat⟩ := (g i).resist (s i) (q i) pos
        have step : enough (setAt s i u) n := by
          refine ⟨next i d, ?_⟩
          intro x hx
          have hxi := hx i
          rw [setAt_self] at hxi
          obtain ⟨old, msg⟩ := compat (x i) hxi
          have prev : inside s x := by
            intro j
            by_cases e : i = j
            · subst j
              exact old
            · have hj := hx j
              rw [setAt_other _ _ _ j e] at hj
              exact hj
          have win := hP x prev
          rw [wins] at win
          exact win i d msg
        have := ih _ step
        have := total_update idx nd s i u hi
        omega
    · omega

/-- Exact direct-sum law for one adversarially chosen truthful local reply. -/
theorem direct_sum (idx : List ι) (nd : idx.Nodup) (all : ∀ i, i ∈ idx)
    (s : Box g) (n : Nat) :
    enough s n ↔ 1 + total idx s ≤ n := by
  classical
  constructor
  · intro h
    have := necessary idx nd s n h
    omega
  · intro h
    exact ⟨strategy s n, strategy_wins idx nd all s n (by omega)⟩

/-! ## Concrete local channels -/

/-- A block's *residual* alternatives after any prior information. -/
structure Pool (A : Type) where
  values : List A
  unique : values.Nodup
  positive : 0 < values.length

section Pools
variable {A : Type}

def Pool.known (x : A) : Pool A := ⟨[x], by simp, by simp⟩

def Pool.first (s : Pool A) : A :=
  s.values.head (List.ne_nil_of_length_pos s.positive)

theorem Pool.first_mem (s : Pool A) : s.first ∈ s.values := List.head_mem _

theorem Pool.two (s : Pool A) (x : A) (hx : x ∈ s.values) (ne : x ≠ s.first) :
    1 < s.values.length := by
  cases s with
  | mk values nd pos =>
    cases values with
    | nil => contradiction
    | cons a as =>
      cases as with
      | nil => exact False.elim (ne (List.eq_of_mem_singleton hx))
      | cons b bs => simp

variable [DecidableEq A]

def Pool.exclude (s : Pool A) (q : A) (h : 1 < s.values.length) : Pool A :=
  ⟨s.values.erase q, s.unique.erase q, by rw [List.length_erase]; split <;> omega⟩

theorem Pool.mem_exclude (s : Pool A) (q : A) (h : 1 < s.values.length) (x : A) :
    x ∈ (s.exclude q h).values ↔ x ≠ q ∧ x ∈ s.values :=
  s.unique.mem_erase_iff

/-- Total even on impossible responses. Only a genuine failure is charged. -/
def Pool.step (s : Pool A) (d : Option A) : Pool A :=
  match d with
  | some x => Pool.known x
  | none => if h : 1 < s.values.length then s.exclude s.first h else s

end Pools

/-- Every failure names a wrong block. The optional correction returns its
true value. A block with only one residual possibility contributes no work. -/
def charge (correct : Bool) (q : Nat) : Nat :=
  if correct then (if 1 < q then 1 else 0) else q - 1

/-- An instantiation proving the local upper and lower certificates. -/
def diagnostic (A : Type) [DecidableEq A] (correct : Bool) : Channel where
  Value := A
  Message := Option A
  State := Pool A
  possible s x := x ∈ s.values
  reply x q d := x ≠ q ∧ d = (if correct then some x else none)
  truthful x q := by simp
  rank s := charge correct s.values.length
  pick s := s.first
  live := Pool.first_mem
  after := Pool.step
  progress := by
    rintro s x d hx ⟨ne, rfl⟩
    have h := s.two x hx ne
    cases correct with
    | true => simp [Pool.step, Pool.known, charge, h]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Pool.step, dif_pos h]
      constructor
      · exact (s.mem_exclude _ h _).mpr ⟨ne, hx⟩
      · simp only [charge, Bool.false_eq_true, ↓reduceIte, Pool.exclude,
          List.length_erase_of_mem s.first_mem]
        omega
  resist := by
    intro s q h
    have many : 1 < s.values.length := by
      by_cases hs : 1 < s.values.length
      · exact hs
      · cases correct <;> simp [charge, hs] at h <;> omega
    let u := s.exclude q many
    cases correct with
    | false =>
      refine ⟨none, u, ?_, ?_⟩
      · simp only [charge, Bool.false_eq_true, ↓reduceIte, u, Pool.exclude,
          List.length_erase]
        split <;> omega
      · intro x hx
        obtain ⟨ne, hm⟩ := (s.mem_exclude q many x).mp hx
        exact ⟨hm, ne, rfl⟩
    | true =>
      refine ⟨some u.first, Pool.known u.first, ?_, ?_⟩
      · simp [charge, Pool.known, many]
      · intro x hx
        have eq : x = u.first := List.eq_of_mem_singleton hx
        subst x
        obtain ⟨ne, hm⟩ := (s.mem_exclude q many u.first).mp u.first_mem
        exact ⟨hm, ne, rfl⟩

/-- Residual candidate sets can have heterogeneous sizes and value types.
`correct i` says whether a rejection naming i includes a correction. -/
theorem mixed_iff (idx : List ι) (nd : idx.Nodup) (all : ∀ i, i ∈ idx)
    (A : ι → Type) [∀ i, DecidableEq (A i)] (correct : ι → Bool)
    (s : ∀ i, Pool (A i)) (n : Nat) :
    enough (g := fun i => diagnostic (A i) (correct i)) s n ↔
      1 + (idx.map fun i => charge (correct i) (s i).values.length).sum ≤ n :=
  direct_sum (g := fun i => diagnostic (A i) (correct i)) idx nd all s n

theorem names_only (idx : List ι) (nd : idx.Nodup) (all : ∀ i, i ∈ idx)
    (A : ι → Type) [∀ i, DecidableEq (A i)] (s : ∀ i, Pool (A i)) (n : Nat) :
    enough (g := fun i => diagnostic (A i) false) s n ↔
      1 + (idx.map fun i => (s i).values.length - 1).sum ≤ n :=
  mixed_iff idx nd all A (fun _ => false) s n

theorem corrections (idx : List ι) (nd : idx.Nodup) (all : ∀ i, i ∈ idx)
    (A : ι → Type) [∀ i, DecidableEq (A i)] (s : ∀ i, Pool (A i)) (n : Nat) :
    enough (g := fun i => diagnostic (A i) true) s n ↔
      1 + (idx.map fun i => if 1 < (s i).values.length then 1 else 0).sum ≤ n :=
  mixed_iff idx nd all A (fun _ => true) s n

/-- A canonical presentation of m coordinates without finite set libraries. -/
def indices (m : Nat) : List (Fin m) := List.ofFn id

theorem indices_nodup (m : Nat) : (indices m).Nodup := by
  rw [indices, List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj h
  simp only [List.getElem_ofFn, id_eq]
  exact fun e => Nat.ne_of_lt h (congrArg Fin.val e)

theorem indices_all (m : Nat) (i : Fin m) : i ∈ indices m :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

/-- Independent unresolved blocks with q alternatives each. -/
def fullPool (q : Nat) (h : 0 < q) : Pool (Fin q) :=
  ⟨indices q, indices_nodup q, by simpa [indices] using h⟩

theorem uniform_iff (m q : Nat) (hq : 0 < q) (correct : Bool) (n : Nat) :
    enough (g := fun _ : Fin m => diagnostic (Fin q) correct)
      (fun _ => fullPool q hq) n ↔
      1 + m * charge correct q ≤ n := by
  rw [mixed_iff (indices m) (indices_nodup m) (indices_all m)
    (fun _ => Fin q) (fun _ => correct) (fun _ => fullPool q hq)]
  have e : (fullPool q hq).values.length = q := by simp [fullPool, indices]
  simp only [e]
  change 1 + ((indices m).map (Function.const (Fin m) (charge correct q))).sum ≤ n ↔ _
  rw [List.map_const, List.sum_replicate_nat]
  simp [indices]

/-- A whole patch has m blocks of w unresolved bits each. A reported
failure names one incorrect block but gives no within-block information. -/
theorem binary_blocks (m w n : Nat) :
    enough (g := fun _ : Fin m => diagnostic (Fin (2^w)) false)
      (fun _ => fullPool (2^w) (Nat.pow_pos (by decide))) n ↔
      1 + m * (2^w - 1) ≤ n :=
  uniform_iff m (2^w) (Nat.pow_pos (by decide)) false n

/-- Returning the correction as well brings the cost down to m+1 submissions
for any positive block width. -/
theorem binary_corrections (m w n : Nat) (hw : 0 < w) :
    enough (g := fun _ : Fin m => diagnostic (Fin (2^w)) true)
      (fun _ => fullPool (2^w) (Nat.pow_pos (by decide))) n ↔
      1 + m ≤ n := by
  rw [uniform_iff]
  have h : 1 < 2^w := by
    cases w with
    | zero => omega
    | succ w =>
      have : 0 < 2^w := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
  simp [charge, h]

end Diagnostics
