import Std

/-!
# A single-bit edit with multiple clean worlds

The repository has one active dialect x in [0,m), for example a particular
version of a common interface. The edit is safe iff a hidden fault bit is
false. A binary routing probe asks whether x is below a chosen threshold.
A local probe at index i reports a failure iff i = x and the fault is present.
All replies are bits and all probes cost one. The editor may interleave probe
types and branch on every reply. The output is always a single enable bit.

In contrast with a single reference world, clean replies to routing probes
now differ across repositories. The gap from a fixed test order can therefore
be exponential in the number of bits of routing information.
-/

namespace Routing

inductive Probe where
  | route (threshold : Nat)
  | test (index : Nat)

def reply (x : Nat) (fault : Bool) : Probe → Bool
  | .route s => decide (x < s)
  | .test i => decide (x = i) && fault

/-- A finite adaptive tree with an explicit continuation for each reply. -/
inductive Plan where
  | stop (enable : Bool)
  | ask (q : Probe) (yes no : Plan)

structure Run where
  enable : Bool
  routes : Nat
  tests : Nat

def Run.charge (out : Run) : Probe → Run
  | .route _ => { out with routes := out.routes + 1 }
  | .test _ => { out with tests := out.tests + 1 }

def run (x : Nat) (fault : Bool) : Plan → Run
  | .stop en => ⟨en, 0, 0⟩
  | .ask q yes no =>
    (if reply x fault q then run x fault yes else run x fault no).charge q

def Correct (m : Nat) (t : Plan) : Prop :=
  ∀ x, x < m → ∀ f, (run x f t).enable = !f

def Within (m b k : Nat) (t : Plan) : Prop :=
  ∀ x, x < m → ∀ f, (run x f t).routes ≤ b ∧ (run x f t).tests ≤ k

def WithinTotal (m d : Nat) (t : Plan) : Prop :=
  ∀ x, x < m → ∀ f, (run x f t).routes + (run x f t).tests ≤ d

/-! ## Lower bounds from clean executions -/

/-- A list containing all local probes that could be encountered on a clean
path within the budgets. At a test the clean continuation is always "no".
At a routing node we must account for both continuations. Impossible branches
may be included, but truncation means they need satisfy no budget hypothesis. -/
def reachable : Plan → Nat → Nat → Nat → List Nat
  | .stop _, _, _, _ => []
  | .ask (.route _) l r, b, k, d =>
    if 0 < b ∧ 0 < d then
      reachable l (b-1) k (d-1) ++ reachable r (b-1) k (d-1)
    else []
  | .ask (.test i) _ r, b, k, d =>
    if 0 < k ∧ 0 < d then i :: reachable r b (k-1) (d-1) else []

theorem reachable_zero (t : Plan) (b k : Nat) : reachable t b k 0 = [] := by
  cases t with
  | stop => rfl
  | ask a => cases a <;> simp [reachable]

theorem must_visit (x : Nat) (t : Plan) {b k d : Nat}
    (hb : (run x false t).routes ≤ b) (hk : (run x false t).tests ≤ k)
    (hd : (run x false t).routes + (run x false t).tests ≤ d)
    (hdiff : (run x false t).enable ≠ (run x true t).enable) :
    x ∈ reachable t b k d := by
  induction t generalizing b k d with
  | stop => exact False.elim (hdiff rfl)
  | ask q l r il ir =>
    cases q with
    | route s =>
      simp only [run, Run.charge, reply] at hb hk hd hdiff
      rw [reachable, if_pos (by omega)]
      apply List.mem_append.mpr
      by_cases h : x < s
      · simp [h] at hb hk hd hdiff
        exact .inl (il (by omega) hk (by omega) hdiff)
      · simp [h] at hb hk hd hdiff
        exact .inr (ir (by omega) hk (by omega) hdiff)
    | test i =>
      simp [run, Run.charge, reply] at hb hk hd hdiff
      rw [reachable, if_pos (by omega)]
      apply List.mem_cons.mpr
      by_cases h : x = i
      · exact .inl h
      · simp [h] at hdiff
        exact .inr (ir hb (by omega) (by omega) hdiff)

theorem reachable_budgets (t : Plan) (b k d : Nat) :
    (reachable t b k d).length ≤ 2^b * k := by
  induction t generalizing b k d with
  | stop => simp [reachable]
  | ask q l r il ir =>
    cases q with
    | route s =>
      rw [reachable]
      split
      · cases b with
        | zero => omega
        | succ b =>
          rw [List.length_append, Nat.pow_succ, Nat.mul_right_comm]
          exact Nat.le_trans (Nat.add_le_add (il b k (d-1)) (ir b k (d-1)))
            (by simp [Nat.mul_two])
      · simp
    | test i =>
      rw [reachable]
      split
      · cases k with
        | zero => omega
        | succ k =>
          rw [List.length_cons, Nat.mul_succ]
          exact Nat.add_le_add (ir b k (d-1)) (Nat.pow_pos (by decide))
      · simp

theorem reachable_depth (t : Plan) (b k d : Nat) :
    (reachable t b k (d+1)).length ≤ 2^d := by
  induction t generalizing b k d with
  | stop => simp [reachable]
  | ask q l r il ir =>
    cases q with
    | route s =>
      rw [reachable]
      split
      · rw [List.length_append, Nat.add_sub_cancel]
        cases d with
        | zero =>
          simp [reachable_zero]
        | succ d =>
          rw [Nat.pow_succ, Nat.mul_two]
          exact Nat.add_le_add (il _ _ d) (ir _ _ d)
      · simp
    | test i =>
      rw [reachable]
      split
      · rw [List.length_cons, Nat.add_sub_cancel]
        cases d with
        | zero =>
          simp [reachable_zero]
        | succ d =>
          rw [Nat.pow_succ, Nat.mul_two]
          exact Nat.add_le_add (ir _ _ d) (Nat.pow_pos (by decide))
      · simp

theorem length_lower {m : Nat} (xs : List Nat) (h : ∀ x, x < m → x ∈ xs) :
    m ≤ xs.length := by
  induction m generalizing xs with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm := h m (by omega)
    have hsub : ∀ x, x < m → x ∈ xs.erase m := by
      intro x hx
      exact (List.mem_erase_of_ne (by omega : x ≠ m)).mpr (h x (by omega))
    have hl := ih _ hsub
    rw [List.length_erase_of_mem hm] at hl
    have : xs.length ≠ 0 := by
      intro hz
      rw [List.length_eq_zero_iff.mp hz] at hm
      contradiction
    omega

theorem reachable_lower {m b k d : Nat} {t : Plan} (hc : Correct m t)
    (hb : Within m b k t) (hd : WithinTotal m d t) :
    m ≤ (reachable t b k d).length := by
  apply length_lower
  intro x hx
  apply must_visit x t (hb x hx false).1 (hb x hx false).2 (hd x hx false)
  rw [hc x hx false, hc x hx true]
  decide

theorem budgets_lower {m b k : Nat} {t : Plan} (hc : Correct m t) (hb : Within m b k t) :
    m ≤ 2^b * k := by
  have hd : WithinTotal m (b+k) t := fun x h f =>
    Nat.add_le_add (hb x h f).1 (hb x h f).2
  exact Nat.le_trans (reachable_lower hc hb hd) (reachable_budgets ..)

theorem depth_lower {m d : Nat} {t : Plan} (hc : Correct m t) (hd : WithinTotal m (d+1) t) :
    m ≤ 2^d := by
  have hb : Within m (d+1) (d+1) t := by
    intro x h f
    have := hd x h f
    omega
  exact Nat.le_trans (reachable_lower hc hb hd) (reachable_depth ..)


/-! ## Matching adaptive strategy -/

/-- Sequentially test k dialects starting at lo. -/
def sweep (lo : Nat) : Nat → Plan
  | 0 => .stop true
  | k+1 => .ask (.test lo) (.stop false) (sweep (lo+1) k)

theorem sweep_spec (lo k x : Nat) (f : Bool) (h : f = true → lo ≤ x ∧ x < lo+k) :
    (run x f (sweep lo k)).enable = !f ∧
    (run x f (sweep lo k)).routes = 0 ∧
    (run x f (sweep lo k)).tests ≤ k := by
  induction k generalizing lo with
  | zero =>
    have hf : f = false := by cases f <;> simp_all <;> omega
    simp [hf, sweep, run]
  | succ k ih =>
    by_cases hit : x = lo ∧ f = true
    · simp [run, sweep, reply, Run.charge, hit.1, hit.2]
    · have ht : f = true → lo+1 ≤ x ∧ x < lo+1+k := by
        intro hf
        have := h hf
        have hne : x ≠ lo := fun he => hit ⟨he, hf⟩
        omega
      simp [sweep, run, reply, Run.charge, hit, ih (lo+1) ht]

/-- Binary-search for a block of k candidates, then sweep that block. -/
def locate (lo k : Nat) : Nat → Plan
  | 0 => sweep lo k
  | b+1 =>
    let mid := lo + 2^b*k
    .ask (.route mid) (locate lo k b) (locate mid k b)

theorem locate_spec (lo k b x : Nat) (f : Bool) (hl : lo ≤ x) (hu : x < lo+2^b*k) :
    (run x f (locate lo k b)).enable = !f ∧
    (run x f (locate lo k b)).routes = b ∧
    (run x f (locate lo k b)).tests ≤ k := by
  induction b generalizing lo with
  | zero =>
    simp only [locate]
    exact sweep_spec lo k x f (fun _ => ⟨hl, by simpa using hu⟩)
  | succ b ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm] at hu
    by_cases h : x < lo + 2^b*k
    · simp [locate, run, reply, Run.charge, h, ih lo hl h]
    · have hs := ih (lo + 2^b*k) (by omega) (by omega)
      simp [locate, run, reply, Run.charge, h, hs]

theorem locate_correct {m b k : Nat} (h : m ≤ 2^b * k) :
    Correct m (locate 0 k b) ∧ Within m b k (locate 0 k b) := by
  have hs (x) (hx : x < m) (f : Bool) :=
    locate_spec 0 k b x f (Nat.zero_le _) (by omega)
  exact ⟨fun x hx f => (hs x hx f).1,
    fun x hx f => ⟨Nat.le_of_eq (hs x hx f).2.1, (hs x hx f).2.2⟩⟩

/-- Exact two-resource law, with arbitrary interleaving allowed. -/
theorem budgets_iff (m b k : Nat) :
    (∃ t, Correct m t ∧ Within m b k t) ↔ m ≤ 2^b * k :=
  ⟨fun ⟨_, hc, hb⟩ => budgets_lower hc hb, fun h => ⟨_, locate_correct h⟩⟩

/-- Exact total-depth law for any positive budget. -/
theorem depth_iff (m d : Nat) :
    (∃ t, Correct m t ∧ WithinTotal m (d+1) t) ↔ m ≤ 2^d := by
  constructor
  · rintro ⟨_, hc, hd⟩
    exact depth_lower hc hd
  · intro h
    obtain ⟨t, hc, hb⟩ := (budgets_iff m d 1).mpr (by simpa)
    exact ⟨t, hc, fun x hx f => Nat.add_le_add (hb x hx f).1 (hb x hx f).2⟩

/-- For 2^n possible dialects, including n = 0, n+1 probes are necessary
and sufficient, counting both route and local probes at unit cost. -/
theorem depth_power (n d : Nat) :
    (∃ t, Correct (2^n) t ∧ WithinTotal (2^n) d t) ↔ n+1 ≤ d := by
  cases d with
  | zero =>
    constructor
    · rintro ⟨t, hc, hd⟩
      have hb : Within (2^n) 0 0 t := by
        intro x h f
        have := hd x h f
        omega
      have ht := budgets_lower hc hb
      have hp : 0 < 2^n := Nat.pow_pos (by decide)
      rw [Nat.mul_zero] at ht
      omega
    · omega
  | succ d =>
    rw [depth_iff]
    constructor
    · intro h
      by_cases hd : n ≤ d
      · omega
      · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d+1 ≤ n)
        have ht := Nat.pow_pos (a := 2) (n := d) (by decide)
        rw [Nat.pow_succ] at hp
        omega
    · intro h
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-! ## Fixed schedules with an arbitrary final decision function -/

/-- An arbitrary decoder may process all observations together. A fixed
schedule stopping early can ignore any unused suffix of its worst-case list. -/
def Fixed (m : Nat) (qs : List Probe) (classify : List Bool → Bool) : Prop :=
  ∀ x, x < m → ∀ f, classify (qs.map (reply x f)) = !f

def localIndex : Probe → Option Nat
  | .route _ => none
  | .test i => some i

theorem fixed_lower {m : Nat} {qs : List Probe} {classify : List Bool → Bool}
    (h : Fixed m qs classify) : m ≤ qs.length := by
  apply Nat.le_trans _ (List.length_filterMap_le localIndex qs)
  apply length_lower
  intro x hx
  by_cases hm : x ∈ qs.filterMap localIndex
  · exact hm
  · have he : qs.map (reply x false) = qs.map (reply x true) := by
      apply List.map_congr_left
      intro q hq
      cases q with
      | route => rfl
      | test i =>
        have hne : x ≠ i := by
          intro hxi
          exact hm (List.mem_filterMap.mpr ⟨_, hq, by simp [localIndex, hxi]⟩)
        simp [reply, hne]
    have he' := congrArg classify he
    rw [h x hx false, h x hx true] at he'
    contradiction

theorem fixed_upper (m : Nat) :
    Fixed m ((List.range m).map Probe.test) (fun bits => !(bits.any id)) := by
  intro x hx f
  cases f <;> simp [reply, List.any_eq_true, hx, Function.comp_def]

/-- Exact fixed schedule cost, even if the fixed probes include routing bits. -/
theorem fixed_iff (m d : Nat) :
    (∃ qs classify, Fixed m qs classify ∧ qs.length ≤ d) ↔ m ≤ d := by
  constructor
  · rintro ⟨_, _, hc, hd⟩
    exact Nat.le_trans (fixed_lower hc) hd
  · intro h
    exact ⟨_, _, fixed_upper m, by simpa⟩

/-! ## Unequal prices and adaptive resource allocation -/

def WithinCost (m p q c : Nat) (t : Plan) : Prop :=
  ∀ x, x < m → ∀ f, p * (run x f t).routes + q * (run x f t).tests ≤ c

/-- Count all dialects that can be distinguished within the clean-path
budget. The witness b,k is one common *capacity* bound. Different runs of
the given t need not have the same split between routing and checking. -/
theorem cost_capacity (t : Plan) (p q c : Nat) :
    ∃ (xs : List Nat) (b k : Nat), xs.length ≤ 2^b*k ∧ p*b + q*k ≤ c ∧
      ∀ x, p * (run x false t).routes + q * (run x false t).tests ≤ c →
        (run x false t).enable ≠ (run x true t).enable → x ∈ xs := by
  induction t generalizing c with
  | stop => exact ⟨[], 0, 0, by simp, by simp, fun _ _ h => False.elim (h rfl)⟩
  | ask a l r il ir =>
    cases a with
    | route s =>
      by_cases h : p ≤ c
      · obtain ⟨ls, bl, kl, hl, cl, vl⟩ := il (c-p)
        obtain ⟨rs, br, kr, hr, cr, vr⟩ := ir (c-p)
        have cap : ∃ b k : Nat, (ls ++ rs).length ≤ 2^b * k ∧ p*b + q*k ≤ c := by
          rw [List.length_append]
          by_cases longer : ls.length ≤ rs.length
          · exact ⟨br+1, kr, by rw [Nat.pow_succ, Nat.mul_right_comm]; omega,
              by rw [Nat.mul_succ]; omega⟩
          · exact ⟨bl+1, kl, by rw [Nat.pow_succ, Nat.mul_right_comm]; omega,
              by rw [Nat.mul_succ]; omega⟩
        obtain ⟨b, k, hcap, hc⟩ := cap
        refine ⟨ls ++ rs, b, k, hcap, hc, ?_⟩
        intro x hx he
        by_cases left : x < s
        · simp [run, reply, Run.charge, left, Nat.mul_succ] at hx he
          exact List.mem_append.mpr (.inl (vl x (by omega) he))
        · simp [run, reply, Run.charge, left, Nat.mul_succ] at hx he
          exact List.mem_append.mpr (.inr (vr x (by omega) he))
      · refine ⟨[], 0, 0, by simp, by simp, ?_⟩
        intro x hx
        simp [run, Run.charge, Nat.mul_succ] at hx
        omega
    | test i =>
      by_cases h : q ≤ c
      · obtain ⟨rs, b, k, hr, cr, vr⟩ := ir (c-q)
        refine ⟨i :: rs, b, k+1, ?_, ?_, ?_⟩
        · rw [List.length_cons, Nat.mul_succ]
          exact Nat.add_le_add hr (Nat.pow_pos (by decide))
        · rw [Nat.mul_succ]
          omega
        · intro x hx he
          by_cases hit : x = i
          · exact List.mem_cons.mpr (.inl hit)
          · simp [run, reply, Run.charge, hit, Nat.mul_succ] at hx he
            exact List.mem_cons.mpr (.inr (vr x (by omega) he))
      · refine ⟨[], 0, 0, by simp, by simp, ?_⟩
        intro x hx
        simp [run, Run.charge, Nat.mul_succ] at hx
        omega

/-- Exact monetary cost frontier with p per route and q per test. This
optimizes over arbitrary interleavings and adaptive reallocations, yet a
single split followed by block search and a sweep attains any feasible
budget. For q > 0 take k = ceil(m / 2^b) when minimizing. -/
theorem weighted_iff (m p q c : Nat) :
    (∃ t, Correct m t ∧ WithinCost m p q c t) ↔
    (∃ b k : Nat, m ≤ 2^b*k ∧ p*b + q*k ≤ c) := by
  constructor
  · rintro ⟨t, ht, hcost⟩
    obtain ⟨xs, b, k, hlen, hc, hv⟩ := cost_capacity t p q c
    refine ⟨b, k, Nat.le_trans (length_lower xs ?_) hlen, hc⟩
    intro x hx
    apply hv x (hcost x hx false)
    rw [ht x hx false, ht x hx true]
    decide
  · rintro ⟨b, k, h, hc⟩
    obtain ⟨t, ht, hb⟩ := (budgets_iff m b k).mpr h
    refine ⟨t, ht, ?_⟩
    intro x hx f
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left p (hb x hx f).1)
      (Nat.mul_le_mul_left q (hb x hx f).2)) hc
end Routing
