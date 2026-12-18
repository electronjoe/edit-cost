import Std

/-!
# The cost of certifying one edit with arbitrary deterministic probes

The output bit must be true in a single known reference world and false in each
listed counterexample world. A "bug" can encode an entire defective system, even
one with multiple interacting defects. Queries can be restricted to legal tests,
contract reads, batch analyses, or any other fixed library of observations.

A decision tree branches on the entire reply. The price of a query is additive
and independent of the path and world. The reference replies and the mapping
from worlds to replies are known to the planner. No computation is charged
between probes. There is no independence assumption on the bugs or tests.
-/

namespace Obligations

variable {Q A B : Type}

/-- The argument `none` is the clean reference. `some b` is counterexample b. -/
structure Model (Q A B : Type) where
  reply : Q → Option B → A
  price : Q → Nat

/-- Terminating adaptive strategy. A true verdict enables the feature. -/
inductive Tree (Q A : Type) where
  | stop (enable : Bool)
  | ask (probe : Q) (next : A → Tree Q A)

variable (m : Model Q A B)

def verdict (w : Option B) : Tree Q A → Bool
  | .stop enable => enable
  | .ask q next => verdict w (next (m.reply q w))

def spent (w : Option B) : Tree Q A → Nat
  | .stop _ => 0
  | .ask q next => m.price q + spent w (next (m.reply q w))

def referencePath : Tree Q A → List Q
  | .stop _ => []
  | .ask q next => q :: referencePath (next (m.reply q none))

def cost : List Q → Nat
  | [] => 0
  | q :: qs => m.price q + cost qs

theorem path_cost (t : Tree Q A) :
    cost m (referencePath m t) = spent m none t := by
  induction t with
  | stop => rfl
  | ask q next ih => simp only [referencePath, cost, spent, ih]

/-- Budget for all worlds under consideration. -/
def Within (bs : List B) (budget : Nat) (t : Tree Q A) : Prop :=
  spent m none t ≤ budget ∧ ∀ b ∈ bs, spent m (some b) t ≤ budget

def Correct (bs : List B) (t : Tree Q A) : Prop :=
  verdict m none t = true ∧ ∀ b ∈ bs, verdict m (some b) t = false

variable [DecidableEq A]

/-- True means this probe detects b by differing from the reference. -/
def detects (q : Q) (b : B) : Bool :=
  decide (m.reply q (some b) ≠ m.reply q none)

/-- True means b remains possible given all reference replies in qs. -/
def missed (b : B) : List Q → Bool
  | [] => true
  | q :: qs => !detects m q b && missed b qs

def Covers (bs : List B) (qs : List Q) : Prop :=
  ∀ b ∈ bs, missed m b qs = false

/-- On an undetected counterexample the entire transcript, hence the output,
agrees with the reference. The direction here is all that the lower bound needs. -/
theorem indistinguishable (b : B) (t : Tree Q A)
    (h : missed m b (referencePath m t) = true) :
    verdict m (some b) t = verdict m none t := by
  induction t with
  | stop => rfl
  | ask q next ih =>
    simp [referencePath, missed, detects] at h
    rw [verdict, verdict, h.1]
    exact ih _ h.2

theorem path_covers {bs : List B} {t : Tree Q A} (h : Correct m bs t) :
    Covers m bs (referencePath m t) := by
  intro b hb
  cases hm : missed m b (referencePath m t) with
  | false => rfl
  | true =>
    have he := indistinguishable m b t hm
    rw [h.1, h.2 b hb] at he
    contradiction

/-- Fixed order with early exit. Full reply structure is reduced to
equality with the known reference. -/
def scan : List Q → Tree Q A
  | [] => .stop true
  | q :: qs => .ask q (fun a => if a = m.reply q none then scan qs else .stop false)

theorem scan_clean (qs : List Q) : verdict m none (scan m qs) = true := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [scan, verdict, ih]

theorem scan_bug (b : B) (qs : List Q) :
    verdict m (some b) (scan m qs) = missed m b qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    by_cases h : m.reply q (some b) = m.reply q none <;>
      simp [scan, verdict, missed, detects, h, ih]

theorem scan_le (w : Option B) (qs : List Q) : spent m w (scan m qs) ≤ cost m qs := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    simp only [scan, spent, cost]
    split
    · exact Nat.add_le_add_left ih _
    · simp [spent]

theorem scan_within (bs : List B) {budget : Nat} {qs : List Q} (hc : cost m qs ≤ budget) :
    Within m bs budget (scan m qs) :=
  ⟨Nat.le_trans (scan_le m none qs) hc,
    fun b _ => Nat.le_trans (scan_le m (some b) qs) hc⟩

/-- Sharp deterministic worst-case characterization, including zero costs,
empty families and infeasible cases. Every feasible budget is characterized
without assuming there exists any separating experiment. -/
theorem exact_iff (bs : List B) (budget : Nat) :
    (∃ t, Correct m bs t ∧ Within m bs budget t) ↔
    (∃ qs, Covers m bs qs ∧ cost m qs ≤ budget) := by
  constructor
  · rintro ⟨t, h, hc⟩
    exact ⟨referencePath m t, path_covers m h, by rw [path_cost]; exact hc.1⟩
  · rintro ⟨qs, h, hc⟩
    refine ⟨scan m qs, ⟨scan_clean m qs, ?_⟩, scan_within m bs hc⟩
    intro b hb
    rw [scan_bug]
    exact h b hb

/-! ## Risk budgets and lower-bound certificates -/

/-- A finite, unnormalized weighted sum. Weights admit exact rational priors
after a common rescaling. Repetitions in bs accumulate mass. -/
def mass (w : B → Nat) (f : B → Bool) : List B → Nat
  | [] => 0
  | b :: bs => (if f b then w b else 0) + mass w f bs

def total (bs : List B) (w : B → Nat) := mass w (fun _ => true) bs

theorem mass_mono (bs : List B) (w : B → Nat) {f g : B → Bool}
    (h : ∀ b, f b = true → g b = true) :
    mass w f bs ≤ mass w g bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    simp only [mass]
    apply Nat.add_le_add _ ih
    cases hf : f b with
    | false => simp
    | true => simp [h b hf]

theorem mass_zero (bs : List B) (w : B → Nat) {f : B → Bool}
    (h : ∀ b ∈ bs, f b = false) : mass w f bs = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have ht := h b (List.mem_cons_self ..)
    have hr := ih (fun c hc => h c (List.mem_cons_of_mem b hc))
    simp [mass, ht, hr]

/-- Total weight of bugs on which the feature would be incorrectly enabled. -/
def risk (bs : List B) (w : B → Nat) (t : Tree Q A) : Nat :=
  mass w (fun b => verdict m (some b) t) bs

def uncovered (bs : List B) (w : B → Nat) (qs : List Q) : Nat :=
  mass w (fun b => missed m b qs) bs

theorem path_risk_le (bs : List B) (w : B → Nat) {t : Tree Q A}
    (h : verdict m none t = true) :
    uncovered m bs w (referencePath m t) ≤ risk m bs w t := by
  apply mass_mono
  intro b hb
  exact (indistinguishable m b t hb).trans h

theorem scan_risk (bs : List B) (w : B → Nat) (qs : List Q) :
    risk m bs w (scan m qs) = uncovered m bs w qs := by
  unfold risk uncovered
  simp only [scan_bug]

/-- Exact risk-budget frontier. The reference must always be accepted.
We allow erroneously enabling the feature on bugs of total weight at most r. -/
theorem risk_iff (bs : List B) (w : B → Nat) (budget r : Nat) :
    (∃ t, verdict m none t = true ∧ risk m bs w t ≤ r ∧ Within m bs budget t) ↔
    (∃ qs, uncovered m bs w qs ≤ r ∧ cost m qs ≤ budget) := by
  constructor
  · rintro ⟨t, ht, hr, hc⟩
    refine ⟨referencePath m t, Nat.le_trans (path_risk_le m bs w ht) hr, ?_⟩
    rw [path_cost]
    exact hc.1
  · rintro ⟨qs, hr, hc⟩
    exact ⟨scan m qs, scan_clean m qs, by rw [scan_risk]; exact hr, scan_within m bs hc⟩

/-- Scale D permits rational bug weights w/D in an LP dual certificate.
For each legal probe, total weight of detected bugs is at most D times price.
The theorem also holds for D = 0, without a ratio interpretation. -/
def Packing (bs : List B) (w : B → Nat) (D : Nat) : Prop :=
  ∀ q, mass w (detects m q) bs ≤ D * m.price q

theorem remove_probe (bs : List B) (w : B → Nat) (q : Q) (qs : List Q) :
    uncovered m bs w qs ≤ mass w (detects m q) bs + uncovered m bs w (q :: qs) := by
  unfold uncovered
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    simp only [mass]
    have ht : (if missed m b qs then w b else 0) ≤
        (if detects m q b then w b else 0) + (if missed m b (q :: qs) then w b else 0) := by
      by_cases hq : detects m q b = true <;>
        by_cases hb : missed m b qs = true <;> simp [missed, hq, hb]
    omega

/-- A dual bound for every query list, even with overlap and repeated probes. -/
theorem packing_bound {bs : List B} {w : B → Nat} {D : Nat}
    (hp : Packing m bs w D) (qs : List Q) :
    total bs w ≤ D * cost m qs + uncovered m bs w qs := by
  induction qs with
  | nil => simp [cost, total, uncovered, missed]
  | cons q qs ih =>
    have hu := remove_probe m bs w q qs
    have hq := hp q
    rw [cost, Nat.mul_add]
    omega

/-- One-sided adaptive cost-risk tradeoff. Only clean-path cost appears. -/
theorem risk_lower {bs : List B} {w : B → Nat} {D : Nat} {t : Tree Q A}
    (hp : Packing m bs w D) (h : verdict m none t = true) :
    total bs w ≤ D * spent m none t + risk m bs w t := by
  have hp' := packing_bound m hp (referencePath m t)
  rw [path_cost] at hp'
  exact Nat.le_trans hp' (Nat.add_le_add_left (path_risk_le m bs w h) _)

/-- Every exact adaptive strategy pays at least the scaled packing value. -/
theorem exact_lower {bs : List B} {w : B → Nat} {D : Nat} {t : Tree Q A}
    (hp : Packing m bs w D) (h : Correct m bs t) :
    total bs w ≤ D * spent m none t := by
  have hr := risk_lower m hp h.1
  have hz : risk m bs w t = 0 := mass_zero bs w h.2
  rwa [hz, Nat.add_zero] at hr

/-- A proposed cover and a matching dual bound certify an exact optimum,
including for adaptive plans. -/
theorem tight_certificate {bs : List B} {w : B → Nat} {D : Nat} {qs : List Q}
    (hp : Packing m bs w D) (hd : 0 < D) (hc : Covers m bs qs)
    (ht : D * cost m qs ≤ total bs w) (budget : Nat) :
    (∃ t, Correct m bs t ∧ Within m bs budget t) ↔ cost m qs ≤ budget := by
  constructor
  · rintro ⟨t, h, hb⟩
    have hl := Nat.le_trans ht (exact_lower m hp h)
    exact Nat.le_trans (Nat.le_of_mul_le_mul_left hl hd) hb.1
  · intro hb
    exact (exact_iff m bs budget).mpr ⟨qs, hc, hb⟩

/-! ## Pointwise normal form and randomized cost lower bounds -/

/-- A fixed order with early exit at the first deviation never costs more on
any world than the adaptive plan from which the order was extracted. -/
theorem scan_path_le (w : Option B) (t : Tree Q A) :
    spent m w (scan m (referencePath m t)) ≤ spent m w t := by
  induction t with
  | stop => exact Nat.le_refl _
  | ask q next ih =>
    simp only [referencePath, scan, spent]
    apply Nat.add_le_add_left
    split
    · rename_i he
      rw [he]
      exact ih _
    · exact Nat.zero_le _

/-- This transformation also works on trees that occasionally reject the
clean reference, e.g. individual members of a randomized strategy. -/
def normalize (t : Tree Q A) : Tree Q A :=
  if verdict m none t then scan m (referencePath m t) else .stop false

/-- Every adaptive strategy is dominated by a fixed probe sequence with
early exit or unconditional rejection. It preserves the reference verdict,
never enables a bug that was not enabled before, and never raises any cost.
Consequently this reduction works for any distribution over worlds and
for any finite random mixture, applied one seed at a time. -/
theorem normal_form (t : Tree Q A) :
    verdict m none (normalize m t) = verdict m none t ∧
    (∀ b, verdict m (some b) (normalize m t) = true → verdict m (some b) t = true) ∧
    (∀ w, spent m w (normalize m t) ≤ spent m w t) := by
  unfold normalize
  cases h : verdict m none t with
  | false => simp [verdict, spent]
  | true =>
    simp only [if_true]
    refine ⟨scan_clean m _, ?_, fun w => scan_path_le m w t⟩
    intro b hb
    rw [scan_bug] at hb
    exact (indistinguishable m b t hb).trans h

/-- Sum over a finite, possibly repeated, list of deterministic strategies.
A uniform draw from the list represents any finite rational mixture. -/
def costSum : List (Tree Q A) → Nat
  | [] => 0
  | t :: ts => spent m none t + costSum ts

def accepts (w : Option B) : List (Tree Q A) → Nat
  | [] => 0
  | t :: ts => (if verdict m w t then 1 else 0) + accepts w ts

def falseWeight (ts : List (Tree Q A)) (w : B → Nat) : List B → Nat
  | [] => 0
  | b :: bs => w b * accepts m (some b) ts + falseWeight ts w bs

omit [DecidableEq A] in
theorem falseWeight_cons (t : Tree Q A) (ts : List (Tree Q A)) (w : B → Nat) (bs : List B) :
    falseWeight m (t :: ts) w bs = risk m bs w t + falseWeight m ts w bs := by
  unfold risk
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [falseWeight, accepts, mass, ih, Nat.mul_add]
    by_cases h : verdict m (some b) t = true <;> simp [h] <;> omega

omit [DecidableEq A] in
theorem falseWeight_nil (w : B → Nat) (bs : List B) : falseWeight m [] w bs = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [falseWeight, accepts, ih]

/-- Weighted lower bound retaining the full error profile for the bugs. -/
theorem mixture_bound {bs : List B} {w : B → Nat} {D : Nat}
    (hp : Packing m bs w D) (ts : List (Tree Q A)) :
    total bs w * accepts m none ts ≤ D * costSum m ts + falseWeight m ts w bs := by
  induction ts with
  | nil => simp [accepts, costSum, falseWeight_nil]
  | cons t ts ih =>
    rw [accepts, costSum, falseWeight_cons, Nat.mul_add, Nat.mul_add]
    by_cases h : verdict m none t = true
    · have hr := risk_lower m hp h
      simp only [h, if_true, Nat.mul_one]
      omega
    · simp only [if_neg h, Nat.mul_zero]
      omega

omit [DecidableEq A] in
theorem falseWeight_le (w : B → Nat) (bs : List B) (ts : List (Tree Q A)) {bad : Nat}
    (hb : ∀ b ∈ bs, accepts m (some b) ts ≤ bad) :
    falseWeight m ts w bs ≤ total bs w * bad := by
  unfold total
  induction bs with
  | nil => simp [mass, falseWeight]
  | cons b bs ih =>
    have ht := hb b (List.mem_cons_self ..)
    have hr := ih (fun c hc => hb c (List.mem_cons_of_mem b hc))
    simp only [mass, if_true, Nat.add_mul, falseWeight]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ht) hr

/-- For a nonempty list of seeds, divide by the list length. If clean acceptance
is at least 1−ε₀ and each bug is accepted with probability at most ε₁, expected
clean cost times D is at least (1−ε₀−ε₁) × total bug weight. Natural subtraction
clips an uninformative nonpositive gap to zero. -/
theorem two_sided_lower {bs : List B} {w : B → Nat} {D : Nat}
    (hp : Packing m bs w D) (ts : List (Tree Q A)) {good bad : Nat}
    (hg : good ≤ accepts m none ts) (hb : ∀ b ∈ bs, accepts m (some b) ts ≤ bad) :
    total bs w * (good - bad) ≤ D * costSum m ts := by
  have hu := Nat.le_trans (Nat.mul_le_mul_left (total bs w) hg) (mixture_bound m hp ts)
  have hv := falseWeight_le m w bs ts hb
  rw [Nat.mul_sub]
  omega

end Obligations
