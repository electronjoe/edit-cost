import Std

/-!
# Binary source answers and patch trials

Each world fixes the repository's compatibility requirements. A plan may
interleave arbitrary yes/no questions about the world with patch trials.
A trial ends the process on success and gives only one rejection signal on
failure. Every proposed solution, even an untested final answer, consumes
a trial. The bounds are per execution path.

The context budget counts *all* binary source answers over the execution.
Computation and retained memory are unrestricted. A fixed window with
unlimited rereads or fresh diagnostics is a different model.
-/

namespace PatchContext

/-- The indices bound cumulative source bits and proposed patches. -/
inductive Plan (W P : Type) : Nat → Nat → Type where
  | stop {b t} : Plan W P b t
  | ask {b t} (q : W → Bool) (yes no : Plan W P b t) : Plan W P (b + 1) t
  | submit {b t} (candidate : P) (onReject : Plan W P b t) : Plan W P b (t + 1)

variable {W P : Type} {b t : Nat}

/-- Many different patches may be acceptable in the same world. -/
def wins (ok : P → W → Bool) {b t : Nat} (plan : Plan W P b t) (w : W) : Bool :=
  match plan with
  | .stop => false
  | .ask q yes no => if q w then wins ok yes w else wins ok no w
  | .submit p next => ok p w || wins ok next w

private theorem count_union (ws : List W) (f g h : W → Bool)
    (sub : ∀ w, f w = true → g w = true ∨ h w = true) :
    ws.countP f ≤ ws.countP g + ws.countP h := by
  induction ws with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    by_cases hf : f a = true
    · rcases sub a hf with hg | hh
      · simp only [hf, hg, if_true]; omega
      · simp only [hf, hh, if_true]; omega
    · rw [if_neg hf]; omega

/-- A patch accepted in at most s worlds gives a coverage bound of s·t·2^b.
The worlds are listed explicitly. Duplicates, if any, count with multiplicity. -/
theorem coverage (ws : List W) (ok : P → W → Bool) (s : Nat)
    (overlap : ∀ p, ws.countP (ok p) ≤ s) (plan : Plan W P b t) :
    ws.countP (wins ok plan) ≤ s * t * 2 ^ b := by
  induction plan with
  | stop => simp [wins]
  | @ask b t q yes no ihY ihN =>
    have h := count_union ws (wins ok (.ask q yes no)) (wins ok yes) (wins ok no)
      (by
        intro w hw
        cases hq : q w
        · exact Or.inr (by simpa [wins, hq] using hw)
        · exact Or.inl (by simpa [wins, hq] using hw))
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    omega
  | @submit b t p next ih =>
    have h := count_union ws (wins ok (.submit p next)) (ok p) (wins ok next)
      (fun _ hw => Bool.or_eq_true_iff.mp hw)
    have hs := overlap p
    have hmul : s ≤ s * 2 ^ b := by
      simpa using Nat.mul_le_mul_left s (show 1 ≤ 2 ^ b from Nat.pow_pos (by decide))
    rw [Nat.mul_succ, Nat.add_mul]
    omega

/-- A world encodes r independent binary requirements, with a distinct r-bit
patch satisfying each world. A fixed feature can have a growing patch. -/
abbrev World (r : Nat) := Fin (2 ^ r)

def worlds (r : Nat) : List (World r) := List.finRange (2 ^ r)

def exactMatch [DecidableEq W] (patch world : W) : Bool := decide (world = patch)

theorem worlds_length (r : Nat) : (worlds r).length = 2 ^ r :=
  List.length_finRange

theorem mem_worlds {r : Nat} (w : World r) : w ∈ worlds r := by
  apply List.mem_iff_getElem.mpr
  refine ⟨w.val, by rw [worlds_length]; exact w.isLt, ?_⟩
  simp [worlds]

theorem worlds_nodup (r : Nat) : (worlds r).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  change (worlds r)[i] ≠ (worlds r)[j]
  simp [worlds, Nat.ne_of_lt hij]

private theorem match_one [DecidableEq W] (ws : List W) (nd : ws.Nodup) (p : W) :
    ws.countP (exactMatch p) ≤ 1 := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    by_cases he : w = p
    · subst w
      have hz : ws.countP (exactMatch p) = 0 := by
        rw [List.countP_eq_length_filter]
        simp [List.filter_eq_nil_iff, exactMatch]
        exact fun a ha hap => hn (hap ▸ ha)
      rw [List.countP_cons, hz]
      simp [exactMatch]
    · simpa [List.countP_cons, exactMatch, he] using ih ht

theorem exact_coverage {r : Nat} (plan : Plan (World r) (World r) b t) :
    (worlds r).countP (wins exactMatch plan) ≤ t * 2 ^ b := by
  simpa using coverage (worlds r) exactMatch 1
    (match_one _ (worlds_nodup r)) plan

/-! Matching constructive upper bound. With no source bits, submit the
listed worlds in order. Otherwise, ask whether the world belongs to the
first block of size t·2^(b−1), then recurse in the indicated block. -/

def guess : (t : Nat) → List W → Plan W W 0 t
  | 0, _ => .stop
  | _ + 1, [] => .stop
  | t + 1, p :: rest => .submit p (guess t rest)

theorem guess_covers [DecidableEq W] (t : Nat) (ws : List W)
    (bound : ws.length ≤ t) (w : W) (hw : w ∈ ws) :
    wins exactMatch (guess t ws) w = true := by
  induction t generalizing ws with
  | zero => simp_all
  | succ t ih =>
    cases ws with
    | nil => simp at hw
    | cons p rest =>
      simp only [guess, wins, Bool.or_eq_true_iff]
      rcases List.mem_cons.mp hw with he | hm
      · exact Or.inl (by simp [exactMatch, he])
      · exact Or.inr (ih rest (by simpa using bound) hm)

def cover [DecidableEq W] : (b t : Nat) → List W → Plan W W b t
  | 0, t, ws => guess t ws
  | b + 1, t, ws =>
    let splitAt := t * 2 ^ b
    let left := ws.take splitAt
    .ask (fun w => decide (w ∈ left)) (cover b t left) (cover b t (ws.drop splitAt))

theorem cover_correct [DecidableEq W] (b t : Nat) (ws : List W)
    (bound : ws.length ≤ t * 2 ^ b) (w : W) (hw : w ∈ ws) :
    wins exactMatch (cover b t ws) w = true := by
  induction b generalizing ws with
  | zero => exact guess_covers t ws (by simpa using bound) w hw
  | succ b ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at bound
    simp only [cover, wins, decide_eq_true_eq]
    split
    · exact ih _ (by rw [List.length_take]; exact Nat.min_le_left ..) (by assumption)
    · apply ih
      · rw [List.length_drop]; omega
      · have hm := List.mem_append.mp
          (show w ∈ ws.take (t * 2 ^ b) ++ ws.drop (t * 2 ^ b) by simpa using hw)
        exact hm.resolve_left (by assumption)

/-- Exact worst-case tradeoff including b > r and zero-trial edge cases. -/
theorem guaranteed_iff (r b t : Nat) :
    (∃ plan : Plan (World r) (World r) b t, ∀ w, wins exactMatch plan w = true) ↔
      2 ^ r ≤ t * 2 ^ b := by
  constructor
  · rintro ⟨plan, h⟩
    have hc := exact_coverage plan
    rw [List.countP_eq_length.mpr (fun w _ => h w), worlds_length] at hc
    exact hc
  · intro h
    exact ⟨cover b t (worlds r), fun w =>
      cover_correct b t _ (by rw [worlds_length]; exact h) w (mem_worlds w)⟩

theorem residual_exponent (r b t : Nat) (hb : b ≤ r) :
    (∃ plan : Plan (World r) (World r) b t, ∀ w, wins exactMatch plan w = true) ↔
      2 ^ (r - b) ≤ t := by
  rw [guaranteed_iff, ← Nat.pow_sub_mul_pow 2 hb]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide)),
    Nat.mul_le_mul_right _⟩

/-- The largest possible number of successes with these budgets. The plan
targets a prefix of the world list, exhausting capacity or the list. -/
theorem sharp_coverage (r b t : Nat) :
    ∃ plan : Plan (World r) (World r) b t,
      (worlds r).countP (wins exactMatch plan) = min (2 ^ r) (t * 2 ^ b) := by
  let n := t * 2 ^ b
  let plan := cover b t ((worlds r).take n)
  refine ⟨plan, Nat.le_antisymm ?_ ?_⟩
  · refine Nat.le_min.mpr ⟨?_, exact_coverage plan⟩
    exact Nat.le_trans List.countP_le_length (Nat.le_of_eq (worlds_length r))
  · have htake : ((worlds r).take n).countP (wins exactMatch plan) =
        ((worlds r).take n).length :=
      List.countP_eq_length.mpr
        (cover_correct b t _ (by rw [List.length_take]; exact Nat.min_le_left ..))
    rw [← List.take_append_drop n (worlds r), List.countP_append, htake,
      List.length_take, worlds_length, Nat.min_comm]
    exact Nat.le_add_right _ _

/-! Average cost under the uniform distribution. Count all proposals through
success. Truncating a successful plan after n trials lets the previous
coverage theorem bound the lower tail of the cost distribution. -/

def trials (ok : P → W → Bool) {b t : Nat} (plan : Plan W P b t) (w : W) : Nat :=
  match plan with
  | .stop => 0
  | .ask q yes no => if q w then trials ok yes w else trials ok no w
  | .submit p next => if ok p w then 1 else trials ok next w + 1

def cut {b t : Nat} (plan : Plan W P b t) (n : Nat) : Plan W P b n :=
  match plan with
  | .stop => .stop
  | .ask q yes no => .ask q (cut yes n) (cut no n)
  | .submit p next =>
    match n with
    | 0 => .stop
    | k + 1 => .submit p (cut next k)

theorem cut_spec (ok : P → W → Bool) (plan : Plan W P b t) (w : W) (n : Nat) :
    wins ok (cut plan n) w = true ↔ wins ok plan w = true ∧ trials ok plan w ≤ n := by
  induction plan generalizing n with
  | stop => simp [wins, cut]
  | ask q _ _ ihY ihN => cases h : q w <;> simp [cut, wins, trials, h, ihY, ihN]
  | submit p _ ih => cases n <;> cases h : ok p w <;> simp [cut, wins, trials, h, ih]

private def capped (ws : List W) (u : W → Nat) (n : Nat) : Nat :=
  (ws.map fun w => min (u w) n).sum

private theorem capped_step (ws : List W) (u : W → Nat) (n : Nat) :
    capped ws u (n+1) + ws.countP (fun w => decide (u w ≤ n)) =
      capped ws u n + ws.length := by
  induction ws with
  | nil => simp [capped]
  | cons w ws ih =>
    simp only [capped, List.map_cons, List.sum_cons, List.countP_cons, List.length_cons,
      decide_eq_true_eq] at *
    split <;> omega

private theorem capped_le (ws : List W) (u : W → Nat) (n : Nat) :
    capped ws u n ≤ (ws.map u).sum := by
  induction ws with
  | nil => simp [capped]
  | cons w ws ih =>
    simp only [capped, List.map_cons, List.sum_cons] at *
    omega

private theorem tail_sum (ws : List W) (u : W → Nat) (K : Nat)
    (limit : ∀ n : Nat, ws.countP (fun w => decide (u w ≤ n)) ≤ n * K) (n : Nat) :
    2 * (n * ws.length) + n * K ≤ 2 * capped ws u n + n * (n * K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := capped_step ws u n
    have l := limit n
    rw [Nat.succ_mul n ws.length, Nat.succ_mul n K, Nat.succ_mul n, Nat.mul_add n]
    omega

/-- For every guaranteed-success plan with b ≤ r, uniformly random worlds
cost at least (2^(r-b) + 1)/2 trials on average. The statement clears
denominators, so it uses only natural numbers. -/
theorem average_lower {r : Nat} (hb : b ≤ r) (plan : Plan (World r) (World r) b t)
    (success : ∀ w, wins exactMatch plan w = true) :
    (2 ^ (r - b) + 1) * 2 ^ r ≤ 2 * ((worlds r).map (trials exactMatch plan)).sum := by
  have h := tail_sum (worlds r) (trials exactMatch plan) (2 ^ b) (by
    intro n
    refine Nat.le_trans (List.countP_mono_left ?_) (exact_coverage (cut plan n))
    intro w _ hw
    exact (cut_spec ..).mpr ⟨success w, of_decide_eq_true hw⟩) (2 ^ (r - b))
  rw [worlds_length, Nat.pow_sub_mul_pow 2 hb] at h
  have hle := capped_le (worlds r) (trials exactMatch plan) (2 ^ (r - b))
  rw [Nat.succ_mul]
  omega

end PatchContext
