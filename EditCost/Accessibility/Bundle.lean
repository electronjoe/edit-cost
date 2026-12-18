import EditCost.Feedback.Diagnostics

/-!
# Priced overlapping reads and local feedback

An editor can navigate a known network of information sources. Opening a
source can disclose any number of target coordinates, with arbitrary overlap.
Availability, prices, transition and scope can depend on the navigation
state. They do not depend on the hidden target. Proposals and failures do
not move the cursor. Submission charges are uniform. One wrong location is
named per failure along with a local response. Every possible response must
be tolerated. The same target is used for the entire run.

The deterministic worst-case optimum equals the cheapest legal path bill
plus the submission price times one plus the sum of residual ranks on
unread coordinates, minimized jointly over paths. An optimal plan may
therefore choose an entire read route in advance, execute it and only then
start proposing patches. The lower bound covers arbitrary interleavings and
read routes adapted to returned values and failure messages.

This uses the local rank certificates of Diagnostics. A lock records a value
learned in a read as an exact rank-zero state. Both concrete channels in
Diagnostics have such locks.
-/

namespace Bundle

open Diagnostics (Channel Patch Box inside total setAt setAt_self setAt_other
  total_update positive_coordinate Pool diagnostic charge)

variable {ι L Q : Type} {g : ι → Channel}

structure Network (ι L Q : Type) where
  allowed : L → Q → Prop
  move : L → Q → L
  price : L → Q → Nat
  scope : L → Q → ι → Bool

structure Locks (g : ι → Channel) where
  lock : (i : ι) → (g i).Value → (g i).State
  exactValue : ∀ i x y, (g i).possible (lock i x) y ↔ y = x
  zero : ∀ i x, (g i).rank (lock i x) = 0

abbrev Answer (g : ι → Channel) := (i : ι) → Option (g i).Value

def observe (scope : ι → Bool) (x : Patch g) : Answer g :=
  fun i => if scope i then some (x i) else none

def prefer (b : Box g) : Patch g := fun i => (g i).pick (b i)

theorem inhabit (b : Box g) : inside b (prefer b) :=
  fun i => (g i).live (b i)

def reveal (locks : Locks g) (scope : ι → Bool) (b : Box g) (a : Answer g) : Box g :=
  fun i => if scope i then locks.lock i ((a i).getD (prefer b i)) else b i

theorem reveal_actual (locks : Locks g) (scope : ι → Bool) (b : Box g)
    (x : Patch g) (hx : inside b x) :
    inside (reveal locks scope b (observe scope x)) x := by
  intro i
  cases h : scope i with
  | false => simpa [reveal,h] using hx i
  | true => simp [reveal,observe,h,locks.exactValue]

theorem reveal_fiber (locks : Locks g) (scope : ι → Bool) (b : Box g)
    (x y : Patch g) (hy : inside b y)
    (hx : inside (reveal locks scope b (observe scope y)) x) :
    inside b x ∧ observe scope x = observe scope y := by
  have he : ∀ i, scope i = true → x i = y i := by
    intro i h
    simpa [reveal, observe, h, locks.exactValue] using hx i
  constructor
  · intro i
    cases h : scope i with
    | false => simpa [reveal,h] using hx i
    | true => rw [he i h]; exact hy i
  · funext i
    cases h : scope i with
    | false => simp [observe,h]
    | true => simp [observe,h,he i h]

/-- A plan need not use all its budget. A stop is a failure, never a free guess.
The branches after a submission are taken exactly for possible local failures. -/
inductive Plan (g : ι → Channel) (Q : Type) where
  | stop
  | read (q : Q) (next : Answer g → Plan g Q)
  | submit (patch : Patch g) (next : (i : ι) → (g i).Message → Plan g Q)

variable (a : Network ι L Q) (s : Nat)

def wins : Plan g Q → L → Nat → Patch g → Prop
  | .stop, _, _, _ => False
  | .read q next, l, n, x =>
      a.allowed l q ∧ a.price l q ≤ n ∧
      wins (next (observe (a.scope l q) x)) (a.move l q) (n - a.price l q) x
  | .submit patch next, l, n, x =>
      s ≤ n ∧ ∀ i d, (g i).reply (x i) (patch i) d → wins (next i d) l (n-s) x

def feasible (b : Box g) (l : L) (n : Nat) : Prop :=
  ∃ plan : Plan g Q, ∀ x, inside b x → wins a s plan l n x

def legal : L → List Q → Prop
  | _, [] => True
  | l, q::rest => a.allowed l q ∧ legal (a.move l q) rest

def bill : L → List Q → Nat
  | _, [] => 0
  | l, q::rest => a.price l q + bill (a.move l q) rest

def visited : L → List Q → ι → Bool
  | _, [], _ => false
  | l, q::rest, i => a.scope l q i || visited (a.move l q) rest i

def remaining (idx : List ι) (b : Box g) (seen : ι → Bool) :=
  (idx.map fun i => if seen i then 0 else (g i).rank (b i)).sum

def price (idx : List ι) (b : Box g) (l : L) (path : List Q) :=
  bill a l path + s * (1 + remaining idx b (visited a l path))

theorem empty_price (idx : List ι) (b : Box g) (l : L) :
    price a s idx b l [] = s * (1 + total idx b) := by
  simp [price,remaining,visited,bill,total]

theorem read_price (locks : Locks g) (idx : List ι) (b : Box g)
    (l : L) (q : Q) (path : List Q) (ans : Answer g) :
    price a s idx b l (q::path) =
    a.price l q + price a s idx (reveal locks (a.scope l q) b ans) (a.move l q) path := by
  unfold price
  rw [bill, Nat.add_assoc]
  have hr : remaining idx b (visited a l (q::path)) =
      remaining idx (reveal locks (a.scope l q) b ans) (visited a (a.move l q) path) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    cases h : a.scope l q i <;> simp [reveal, visited, h, locks.zero]
  rw [hr]

theorem remaining_eq (idx : List ι) (b : Box g) (seen : ι → Bool) :
    remaining idx b seen = total (idx.filter fun i => !seen i) b := by
  induction idx with
  | nil => simp [remaining,total]
  | cons i rest ih =>
    unfold remaining total at *
    cases h : seen i <;> simp [h,ih]

theorem residual_step [DecidableEq ι] (idx : List ι) (nd : idx.Nodup)
    (b : Box g) (i : ι) (u : (g i).State)
    (hu : (g i).rank (b i) ≤ (g i).rank u + 1) (seen : ι → Bool) :
    remaining idx b seen ≤ 1 + remaining idx (setAt b i u) seen := by
  rw [remaining_eq, remaining_eq]
  let r := idx.filter fun j => !seen j
  change total r b ≤ 1 + total r (setAt b i u)
  by_cases hi : i ∈ r
  · have := total_update r (nd.filter _) b i u hi
    omega
  · have he : total r (setAt b i u) = total r b := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j hj
      rw [setAt_other _ _ _ j (by rintro rfl; contradiction)]
    omega

/-- Along a resisting path, the editor pays at least the price of some
legal read route followed by clearing the residual ranks. The lower bound
pays no penalty for overlaps: a single read can erase many ranks at once. -/
theorem lower (locks : Locks g) (idx : List ι) (nd : idx.Nodup)
    (plan : Plan g Q) (b : Box g) (l : L) (n : Nat)
    (h : ∀ x, inside b x → wins a s plan l n x) :
    ∃ path, legal a l path ∧ price a s idx b l path ≤ n := by
  classical
  induction plan generalizing b l n with
  | stop => exact False.elim (h (prefer b) (inhabit b))
  | read q next ih =>
    let ans := observe (a.scope l q) (prefer b)
    let u := reveal locks (a.scope l q) b ans
    have h0 := h (prefer b) (inhabit b)
    rw [wins] at h0
    have sub : ∀ x, inside u x →
        wins a s (next ans) (a.move l q) (n - a.price l q) x := by
      intro x hx
      obtain ⟨prior,same⟩ := reveal_fiber locks (a.scope l q) b x (prefer b) (inhabit b) hx
      have this := h x prior
      rw [wins,same] at this
      exact this.2.2
    obtain ⟨path,hl,hp⟩ := ih ans u (a.move l q) (n - a.price l q) sub
    refine ⟨q::path,⟨h0.1,hl⟩,?_⟩
    rw [read_price a s locks _ _ _ _ _ ans]
    change a.price l q + price a s idx u (a.move l q) path ≤ n
    omega
  | submit patch next ih =>
    have h0 := h (prefer b) (inhabit b)
    rw [wins] at h0
    by_cases pos : 0 < total idx b
    · obtain ⟨i,_,hi⟩ := positive_coordinate idx b pos
      obtain ⟨d,u,hu,compat⟩ := (g i).resist (b i) (patch i) hi
      have sub : ∀ x, inside (setAt b i u) x → wins a s (next i d) l (n-s) x := by
        intro x hx
        have hu' := hx i
        rw [setAt_self] at hu'
        obtain ⟨old,msg⟩ := compat (x i) hu'
        have prev : inside b x := by
          intro j
          by_cases e : i = j
          · subst j; exact old
          · have hj := hx j
            rw [setAt_other _ _ _ j e] at hj
            exact hj
        have this := h x prev
        rw [wins] at this
        exact this.2 i d msg
      obtain ⟨path,hl,hp⟩ := ih i d (setAt b i u) l (n-s) sub
      refine ⟨path,hl,?_⟩
      have step := residual_step idx nd b i u hu (visited a l path)
      have bound := Nat.mul_le_mul_left s (Nat.add_le_add_left step 1)
      rw [Nat.mul_add s 1 (1 + _),Nat.mul_one] at bound
      unfold price at *
      omega
    · refine ⟨[], trivial, ?_⟩
      rw [empty_price, Nat.eq_zero_of_not_pos pos, Nat.add_zero, Nat.mul_one]
      exact h0.1

/-- Embed a strategy that only submits guesses. -/
def lift : {n : Nat} → Diagnostics.Plan g n → Plan g Q
  | _, .stop => .stop
  | _, .submit patch next => .submit patch fun i d => lift (next i d)

theorem submit_wins (l : L) (x : Patch g) {k : Nat} (plan : Diagnostics.Plan g k)
    (n : Nat) (cost : s*k ≤ n) (h : Diagnostics.wins plan x) :
    wins a s (lift plan) l n x := by
  induction plan generalizing n with
  | stop => exact False.elim h
  | submit patch next ih =>
    rw [Nat.mul_succ] at cost
    rw [Diagnostics.wins] at h
    rw [lift,wins]
    exact ⟨by omega,fun i d hd => ih i d (n-s) (by omega) (h i d hd)⟩

/-- One fixed route suffices ahead of all proposals. -/
theorem upper (locks : Locks g) (idx : List ι) (nd : idx.Nodup)
    (all : ∀ i, i ∈ idx) (b : Box g) (l : L) (path : List Q) (n : Nat)
    (hl : legal a l path) (hp : price a s idx b l path ≤ n) :
    feasible a s b l n := by
  classical
  induction path generalizing l b n with
  | nil =>
    rw [empty_price] at hp
    obtain ⟨plan,good⟩ := (Diagnostics.direct_sum idx nd all b (1+total idx b)).mpr
      (Nat.le_refl _)
    exact ⟨lift plan,fun x hx => submit_wins a s l x plan n hp (good x hx)⟩
  | cons q path ih =>
    rw [legal] at hl
    have afford : a.price l q ≤ n := by
      rw [read_price a s locks _ _ _ _ _ (observe (a.scope l q) (prefer b))] at hp
      omega
    have every : ∀ ans : Answer g,
        feasible a s (reveal locks (a.scope l q) b ans) (a.move l q) (n-a.price l q) := by
      intro ans
      rw [read_price a s locks _ _ _ _ _ ans] at hp
      exact ih _ _ _ hl.2 (by omega)
    refine ⟨.read q (fun ans => Classical.choose (every ans)),?_⟩
    intro x hx
    rw [wins]
    exact ⟨hl.1,afford, Classical.choose_spec (every _) x (reveal_actual _ _ _ x hx)⟩

/-- A path minimum is represented by a budget threshold, also for networks
with cycles, zero prices, infinitely many cursor states or infinitely many reads. -/
theorem optimum (locks : Locks g) (idx : List ι) (nd : idx.Nodup)
    (all : ∀ i, i ∈ idx) (b : Box g) (l : L) (n : Nat) :
    feasible a s b l n ↔
      ∃ path, legal a l path ∧ price a s idx b l path ≤ n := by
  constructor
  · rintro ⟨plan,h⟩
    exact lower a s locks idx nd plan b l n h
  · rintro ⟨path,hl,hp⟩
    exact upper a s locks idx nd all b l path n hl hp

/-- Concrete diagnostics may supply just the failed block name, or also
reveal its correct value, chosen separately for each block. -/
def diagnosticLocks (A : ι → Type) [∀ i, DecidableEq (A i)] (correct : ι → Bool) :
    Locks (fun i => diagnostic (A i) (correct i)) where
  lock _ x := Pool.known x
  exactValue := by
    intro i x y
    change y ∈ [x] ↔ y = x
    simp
  zero := by
    intro i x
    change charge (correct i) 1 = 0
    simp [charge]

theorem mixed (idx : List ι) (nd : idx.Nodup) (all : ∀ i, i ∈ idx)
    (A : ι → Type) [∀ i, DecidableEq (A i)] (correct : ι → Bool)
    (b : ∀ i, Pool (A i)) (l : L) (n : Nat) :
    feasible (g := fun i => diagnostic (A i) (correct i)) a s b l n ↔
      ∃ path, legal a l path ∧
        bill a l path + s * (1 + (idx.map fun i =>
          if visited a l path i then 0 else charge (correct i) (b i).values.length).sum)
          ≤ n :=
  optimum a s (diagnosticLocks A correct) idx nd all b l n

theorem names_only (idx : List ι) (nd : idx.Nodup) (all : ∀ i, i ∈ idx)
    (A : ι → Type) [∀ i, DecidableEq (A i)]
    (b : ∀ i, Pool (A i)) (l : L) (n : Nat) :
    feasible (g := fun i => diagnostic (A i) false) a s b l n ↔
      ∃ path, legal a l path ∧
        bill a l path + s * (1 + (idx.map fun i =>
          if visited a l path i then 0 else (b i).values.length - 1).sum)
          ≤ n :=
  mixed a s idx nd all A (fun _ => false) b l n

/-- A fixed portfolio of overlapping documents with no cursor constraints. -/
def library (cost : Q → Nat) (contains : Q → ι → Bool) : Network ι Unit Q where
  allowed _ _ := True
  move _ _ := ()
  price _ q := cost q
  scope _ q := contains q

theorem static_path (cost : Q → Nat) (contains : Q → ι → Bool) (qs : List Q) :
    legal (library cost contains) () qs ∧
    bill (library cost contains) () qs = (qs.map cost).sum ∧
    ∀ i, visited (library cost contains) () qs i = qs.any fun q => contains q i := by
  induction qs with
  | nil => simp [legal,bill,visited]
  | cons q rest ih =>
    obtain ⟨hl,hb,hv⟩ := ih
    simp [legal,bill,visited,library] at *
    exact ⟨hl,hb,fun i => by rw [hv]⟩

theorem portfolio (cost : Q → Nat) (contains : Q → ι → Bool)
    (idx : List ι) (nd : idx.Nodup) (all : ∀ i, i ∈ idx)
    (A : ι → Type) [∀ i, DecidableEq (A i)] (b : ∀ i, Pool (A i)) (n : Nat) :
    feasible (g := fun i => diagnostic (A i) false) (library cost contains) s b () n ↔
      ∃ qs : List Q, (qs.map cost).sum + s * (1 + (idx.map fun i =>
        if qs.any (fun q => contains q i) then 0 else (b i).values.length - 1).sum) ≤ n := by
  rw [names_only (library cost contains) s idx nd all A b () n]
  apply exists_congr
  intro path
  obtain ⟨hl,hb,hv⟩ := static_path cost contains path
  simp only [hl,hb,hv,true_and]

end Bundle
