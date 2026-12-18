import EditCost.Feedback.Diagnostics

/-!
# All failed coordinates reported together

This changes only the response rule from Diagnostics.lean. The same product
sets, block channels, and whole-patch cost apply. At every failed submission,
every incorrect coordinate gives a truthful local response. Correct coordinates
are silent. Local channels may be heterogeneous and nondeterministic.

`max_iff` proves that the worst-case number of submissions is one plus the
maximum local rank, with empty maximum zero. `names_only` covers a validator
returning just the set of all wrong coordinates. Here a block is the finest
location the validator can identify.
-/

namespace Parallel

open Diagnostics (Channel Pool Patch Box inside diagnostic charge fullPool setAt setAt_self setAt_other)

variable {ι : Type} {g : ι → Channel}

abbrev Report (g : ι → Channel) := (i : ι) → Option (g i).Message

def says (c : Channel) (x q : c.Value) : Option c.Message → Prop
  | none => x = q
  | some d => c.reply x q d

def valid (x q : Patch g) (r : Report g) : Prop :=
  ∀ i, says (g i) (x i) (q i) (r i)

/-- All wrong coordinates have at least one possible report. -/
theorem can_report (x q : Patch g) : ∃ r, valid x q r := by
  classical
  have local_report : ∀ i, ∃ d, says (g i) (x i) (q i) d := by
    intro i
    by_cases e : x i = q i
    · exact ⟨none, e⟩
    · obtain ⟨d, hd⟩ := ((g i).truthful _ _).mpr e
      exact ⟨some d, hd⟩
  exact ⟨fun i => Classical.choose (local_report i),
    fun i => Classical.choose_spec (local_report i)⟩

theorem silent_iff (x q : Patch g) (r : Report g) (hr : valid x q r) (i : ι) :
    r i = none ↔ x i = q i := by
  have h := hr i
  cases e : r i with
  | none => rw [e] at h; exact ⟨fun _ => h, fun _ => rfl⟩
  | some d =>
    rw [e] at h
    have ne := ((g i).truthful _ _).mp ⟨d, h⟩
    simp [ne]

inductive Plan (g : ι → Channel) : Nat → Type where
  | stop : Plan g 0
  | submit {n} (q : Patch g) (next : Report g → Plan g n) : Plan g (n+1)

def wins : {n : Nat} → Plan g n → Patch g → Prop
  | _, .stop, _ => False
  | _, .submit q next, x =>
    ∀ r, valid x q r → x ≠ q → wins (next r) x

def enough (s : Box g) (n : Nat) : Prop :=
  ∃ P : Plan g n, ∀ x, inside s x → wins P x

def picks (s : Box g) : Patch g := fun i => (g i).pick (s i)

def update (s : Box g) (r : Report g) : Box g := fun i =>
  match r i with
  | none => s i
  | some d => (g i).after (s i) d

def strategy (s : Box g) : (n : Nat) → Plan g n
  | 0 => .stop
  | n+1 => .submit (picks s) fun r => strategy (update s r) n

/-- Every incorrect coordinate makes progress simultaneously. Coordinates
already correct stay correct. Their remaining ranks need not decrease. -/
theorem strategy_wins (s : Box g) (n : Nat) (x : Patch g) (hx : inside s x)
    (pos : 0 < n) (small : ∀ i, x i ≠ picks s i → (g i).rank (s i) < n) :
    wins (strategy s n) x := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [strategy, wins]
    intro r hr ne
    have drops : ∀ i, (g i).possible (update s r i) (x i) ∧
        (x i ≠ picks (update s r) i → (g i).rank (update s r i) < n) := by
      intro i
      have hi := hr i
      cases e : r i with
      | none =>
        have same : x i = picks s i := (silent_iff _ _ _ hr i).mp e
        have unchanged : update s r i = s i := by simp [update, e]
        rw [unchanged]
        exact ⟨hx i, fun hne => False.elim (hne (by
          change x i = (g i).pick (update s r i)
          rw [unchanged]
          exact same))⟩
      | some d =>
        rw [e] at hi
        obtain ⟨hnew, hlt⟩ := (g i).progress (s i) (x i) d (hx i) hi
        have bad : x i ≠ picks s i := ((g i).truthful _ _).mp ⟨d, hi⟩
        have hsmall := small i bad
        have changed : update s r i = (g i).after (s i) d := by simp [update, e]
        rw [changed]
        exact ⟨hnew, fun _ => by omega⟩
    have np : 0 < n := by
      obtain ⟨i, hi⟩ := Classical.not_forall.mp (show ¬∀ i, x i = picks s i from
        fun he => ne (funext he))
      have hi' := hr i
      cases e : r i with
      | none => exact False.elim (hi ((silent_iff _ _ _ hr i).mp e))
      | some d =>
        rw [e] at hi'
        have := ((g i).progress (s i) (x i) d (hx i) hi').2
        have := small i hi
        omega
    exact ih _ (fun i => (drops i).1) np (fun i => (drops i).2)

/-- Even when every other coordinate is fixed and known, one adversarial
coordinate i still forces its full local cost. One legal joint response is
formed by retaining the true reports elsewhere and varying only i. -/
theorem local_lower (i : ι) (n : Nat) (s : Box g) (P : Plan g n)
    (hP : ∀ x, (g i).possible (s i) (x i) →
      (∀ j, i ≠ j → x j = picks s j) → wins P x) :
    (g i).rank (s i) < n := by
  classical
  induction n generalizing s with
  | zero =>
    cases P
    exact False.elim (hP (picks s) ((g i).live _) (fun _ _ => rfl))
  | succ n ih =>
    cases P with
    | submit q next =>
      by_cases h : 0 < (g i).rank (s i)
      · obtain ⟨d, u, hu, compat⟩ := (g i).resist (s i) (q i) h
        obtain ⟨r, hr⟩ := can_report (picks s) q
        let r' : Report g := fun j => if e : i = j then e ▸ some d else r j
        have sub : (g i).rank (setAt s i u i) < n := by
          apply ih (setAt s i u) (next r')
          intro x hx fixed
          rw [setAt_self] at hx
          obtain ⟨old, msg⟩ := compat (x i) hx
          have other : ∀ j, i ≠ j → x j = picks s j := by
            intro j ne
            have := fixed j ne
            change x j = (g j).pick (setAt s i u j) at this
            rw [setAt_other _ _ _ j ne] at this
            exact this
          have prev := hP x old other
          rw [wins] at prev
          apply prev r'
          · intro j
            by_cases e : i = j
            · subst j
              have : r' i = some d := by simp [r']
              rw [this]
              exact msg
            · have : r' j = r j := by simp [r', e]
              rw [this, other j e]
              exact hr j
          · intro eq
            exact ((g i).truthful _ _).mp ⟨d, msg⟩ (congrFun eq i)
        rw [setAt_self] at sub
        omega
      · omega

/-- Exact parallel rule, expressed pointwise so even an empty index type
requires the one successful submission. No finite enumeration is needed. -/
theorem max_iff (s : Box g) (n : Nat) :
    enough s n ↔ 0 < n ∧ ∀ i, (g i).rank (s i) < n := by
  constructor
  · rintro ⟨P, hP⟩
    constructor
    · cases n with
      | zero =>
        cases P
        exact False.elim (hP (picks s) (fun i => (g i).live _))
      | succ n => omega
    · intro i
      apply local_lower i n s P
      intro x hx fixed
      apply hP x
      intro j
      by_cases e : i = j
      · subst j
        exact hx
      · rw [fixed j e]
        exact (g j).live _
  · rintro ⟨hn, h⟩
    exact ⟨strategy s n, fun x hx => strategy_wins s n x hx hn (fun i _ => h i)⟩

/-- Per-coordinate choice of flag-only or exact-correction feedback. -/
theorem mixed_iff (A : ι → Type) [∀ i, DecidableEq (A i)] (correct : ι → Bool)
    (s : ∀ i, Pool (A i)) (n : Nat) :
    enough (g := fun i => diagnostic (A i) (correct i)) s n ↔
      0 < n ∧ ∀ i, charge (correct i) (s i).values.length < n :=
  max_iff (g := fun i => diagnostic (A i) (correct i)) s n

theorem names_only (A : ι → Type) [∀ i, DecidableEq (A i)]
    (s : ∀ i, Pool (A i)) (n : Nat) :
    enough (g := fun i => diagnostic (A i) false) s n ↔
      0 < n ∧ ∀ i, (s i).values.length ≤ n := by
  rw [mixed_iff A (fun _ => false) s n]
  simp only [charge, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun i => by have := h i; omega⟩
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun i => by have := h i; omega⟩

theorem binary_blocks (m w n : Nat) (hm : 0 < m) :
    enough (g := fun _ : Fin m => diagnostic (Fin (2^w)) false)
      (fun _ => fullPool (2^w) (Nat.pow_pos (by decide))) n ↔
      2^w ≤ n := by
  rw [names_only (fun _ : Fin m => Fin (2^w)) (fun _ => fullPool (2^w) (Nat.pow_pos (by decide)))]
  simp only [fullPool, Diagnostics.indices, List.length_ofFn]
  constructor
  · exact fun h => h.2 ⟨0, hm⟩
  · intro h
    exact ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h, fun _ => h⟩

theorem binary_corrections (m w n : Nat) (hm : 0 < m) (hw : 0 < w) :
    enough (g := fun _ : Fin m => diagnostic (Fin (2^w)) true)
      (fun _ => fullPool (2^w) (Nat.pow_pos (by decide))) n ↔
      2 ≤ n := by
  rw [mixed_iff (fun _ : Fin m => Fin (2^w)) (fun _ => true)
    (fun _ => fullPool (2^w) (Nat.pow_pos (by decide)))]
  have h : 1 < 2^w := by
    cases w with
    | zero => omega
    | succ w =>
      have : 0 < 2^w := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
  simp only [fullPool, Diagnostics.indices, List.length_ofFn, charge, ↓reduceIte, h]
  constructor
  · exact fun hh => hh.2 ⟨0, hm⟩
  · intro hh
    exact ⟨by omega, fun _ => hh⟩

end Parallel
