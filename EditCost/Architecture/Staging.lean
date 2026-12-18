import Std

/-!
# Fixed final diff, exponentially long valid migration

The induced hypercube path in Gopalan, Kolaitis, Maneva and Papadimitriou,
"The Connectivity of Boolean Satisfiability: Computational and Structural
Dichotomies" (2009), Lemma 3.7, reinterpreted as a migration. Here n
counts *pairs* of switches. Each live state must be
legal, and the cost is the number of live transitions. No bound is placed
on the planner's information, computation or memory.
-/

namespace Staging

/-- The pair 10 is disallowed by the local protocol. -/
inductive Mode where
  | off | bridge | on
  deriving DecidableEq, Repr

def bits : Mode → Bool × Bool
  | .off => (false, false)
  | .bridge => (false, true)
  | .on => (true, true)

/-- The top module is stored first. The remaining modules are its dependencies. -/
inductive State : Nat → Type where
  | empty : State 0
  | layer {n : Nat} : Mode → State n → State (n + 1)
  deriving Repr

open Mode State

def start : (n : Nat) → State n
  | 0 => empty
  | n + 1 => layer off (start n)

def goal : (n : Nat) → State n
  | 0 => empty
  | n + 1 => layer on (start n)

/-- A module in transition needs its lower stack in that stack's goal state. -/
def Valid : {n : Nat} → State n → Prop
  | _, empty => True
  | n + 1, layer m s => Valid s ∧ (m = bridge → s = goal n)

@[simp] theorem valid_start (n : Nat) : Valid (start n) := by
  induction n with
  | zero => simp [start, Valid]
  | succ n ih => simp [start, Valid, ih]

@[simp] theorem valid_goal (n : Nat) : Valid (goal n) := by
  cases n <;> simp [goal, Valid]

/-! A linear-size implementation of the dependency rule. Each layer reads
three summary bits from the preceding layer and its own two bits. -/

structure Summary where
  atStart : Bool
  atGoal : Bool
  legal : Bool

def summarize : {n : Nat} → State n → Summary
  | _, empty => ⟨true, true, true⟩
  | _, layer m s =>
    let a := summarize s
    ⟨m == off && a.atStart,
     m == on && a.atStart,
     a.legal && (m != bridge || a.atGoal)⟩

theorem summarize_spec {n : Nat} (s : State n) :
    ((summarize s).atStart = true ↔ s = start n) ∧
    ((summarize s).atGoal = true ↔ s = goal n) ∧
    ((summarize s).legal = true ↔ Valid s) := by
  induction s with
  | empty => simp [start, goal, summarize, Valid]
  | layer m s ih =>
    rcases ih with ⟨hs, hg, hv⟩
    cases m <;> simp [summarize, Valid, start, goal, hs, hg, hv]

/-! Count switch flips on the two physical bits of each pair. -/

def flips (m k : Mode) : Nat :=
  (if (bits m).1 = (bits k).1 then 0 else 1) +
  (if (bits m).2 = (bits k).2 then 0 else 1)

def hamming : {n : Nat} → State n → State n → Nat
  | _, empty, empty => 0
  | _, layer m s, layer k t => flips m k + hamming s t

@[simp] theorem flips_zero (m k : Mode) : flips m k = 0 ↔ m = k := by
  cases m <;> cases k <;> decide

@[simp] theorem flips_self (m : Mode) : flips m m = 0 := (flips_zero m m).mpr rfl

theorem hamming_symm {n : Nat} (s t : State n) : hamming s t = hamming t s := by
  induction s with
  | empty => cases t; rfl
  | layer m s ih =>
    cases t with
    | layer k t =>
      have e : flips m k = flips k m := by cases m <;> cases k <;> decide
      simp only [hamming, e, ih t]

@[simp] theorem hamming_zero {n : Nat} (s t : State n) :
    hamming s t = 0 ↔ s = t := by
  induction s with
  | empty => cases t; simp [hamming]
  | layer m s ih => cases t; simp [hamming, ih]

@[simp] theorem hamming_self {n : Nat} (s : State n) :
    hamming s s = 0 := (hamming_zero s s).mpr rfl

theorem fixed_diff (n : Nat) : hamming (start (n+1)) (goal (n+1)) = 2 := by
  simp [start, goal, hamming, flips, bits]

/-- A walk is any finite concatenation of valid deployments. The budget
bounds the physical switch flips in *each* atomic deployment. -/
inductive Walk (budget : Nat) {n : Nat} : State n → State n → Nat → Prop where
  | stay {s} : Valid s → Walk budget s s 0
  | move {s t} : Valid s → Valid t → 0 < hamming s t → hamming s t ≤ budget →
      Walk budget s t 1
  | append {s t u a b} : Walk budget s t a → Walk budget t u b →
      Walk budget s u (a+b)

variable {n budget a : Nat} {s t : State n}

theorem Walk.reverse (w : Walk budget s t a) : Walk budget t s a := by
  induction w with
  | stay h => exact .stay h
  | @move s t hs ht pos lim =>
    rw [hamming_symm] at pos lim
    exact .move ht hs pos lim
  | append _ _ ih1 ih2 => rw [Nat.add_comm]; exact ih2.append ih1

theorem Walk.lift (w : Walk budget s t a) (m : Mode) (hm : m ≠ bridge) :
    Walk budget (layer m s) (layer m t) a := by
  induction w with
  | stay h => exact .stay (by simp [Valid, hm, h])
  | move hs ht pos lim =>
    apply Walk.move <;> simp [Valid, hm, hs, ht, hamming, pos, lim]
  | append _ _ ih1 ih2 => exact ih1.append ih2

/-! A rank that increases down the off copy of the path and decreases
down the on copy. The only legal bridge is between their far endpoints. -/

def distance : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * distance n + 2

theorem distance_closed (n : Nat) : distance n = 2^(n+1) - 2 := by
  suffices distance n + 2 = 2^(n+1) by omega
  induction n with
  | zero => decide
  | succ n ih =>
    rw [distance, Nat.pow_succ, ← ih]
    omega

def rank : {n : Nat} → State n → Nat
  | _, empty => 0
  | _, layer off s => rank s
  | n+1, layer bridge _ => distance n + 1
  | n+1, layer on s => distance (n+1) - rank s

@[simp] theorem start_rank (n : Nat) : rank (start n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [start, rank] using ih

@[simp] theorem goal_rank (n : Nat) : rank (goal n) = distance n := by
  cases n <;> simp [goal, rank, distance]

theorem rank_le {n : Nat} (s : State n) : rank s ≤ distance n := by
  induction s with
  | empty => exact Nat.le_refl 0
  | layer m s ih => cases m <;> simp only [rank, distance] <;> omega

theorem rank_step (hs : Valid s) (ht : Valid t) (h : hamming s t = 1) :
    rank t = rank s + 1 ∨ rank s = rank t + 1 := by
  induction s with
  | empty => cases t; simp [hamming] at h
  | @layer n m s ih =>
    cases t with
    | layer k t =>
      simp only [Valid] at hs ht
      have recStep := ih (t := t) hs.1 ht.1
      cases m <;> cases k <;> simp [hamming, flips, bits] at h
      -- Two bridge states would share the same lower stack.
      case bridge.bridge =>
        have same := (hs.2 rfl).trans (ht.2 rfl).symm
        subst t
        simp at h
      all_goals first
        -- A direct off/on change spends two flips.
        | omega
        -- Within a copy, use the inductive hypothesis.
        | have hr := recStep h
          have rs := rank_le s
          have rt := rank_le t
          simp only [rank, distance]
          omega
        -- Crossing a bridge forces the identical lower stack to be at goal.
        | subst t
          first | have hs' := hs.2 rfl; subst s | have ht' := ht.2 rfl; subst s
          simp only [rank, goal_rank, distance, true_or, or_true] <;> omega

theorem Walk.rank_bound (w : Walk 1 s t a) : rank t ≤ rank s + a := by
  induction w with
  | stay h => simp
  | move hs ht pos lim =>
    have difference := rank_step hs ht (by omega)
    omega
  | append _ _ ih1 ih2 => omega

theorem staged_lower (w : Walk 1 (start n) (goal n) a) : 2^(n+1) - 2 ≤ a := by
  simpa [distance_closed] using w.rank_bound

/-- Prepare the lower stack, change the two top switches in succession,
then undo the preparation with the top pair held on. -/
theorem staged_path (n : Nat) : Walk 1 (start n) (goal n) (distance n) := by
  induction n with
  | zero => exact .stay (valid_start 0)
  | succ n ih =>
    have leave := ih.lift off (by decide)
    have arrive := ih.reverse.lift on (by decide)
    have step₁ : Walk 1 (layer off (goal n)) (layer bridge (goal n)) 1 := by
      apply Walk.move <;> simp [Valid, hamming, flips, bits]
    have step₂ : Walk 1 (layer bridge (goal n)) (layer on (goal n)) 1 := by
      apply Walk.move <;> simp [Valid, hamming, flips, bits]
    rw [show distance (n+1) = distance n + 1 + 1 + distance n by rw [distance]; omega]
    exact ((leave.append step₁).append step₂).append arrive

/-- The optimum over *all* legal schedules, even for an omniscient planner. -/
theorem shortest_staged (n : Nat) :
    Walk 1 (start n) (goal n) (2^(n+1) - 2) ∧
    ∀ a, Walk 1 (start n) (goal n) a → 2^(n+1) - 2 ≤ a :=
  ⟨by rw [← distance_closed]; exact staged_path n, fun _ w => staged_lower w⟩

/-- With atomic two-bit deployments even a large stack takes one move. -/
theorem atomic_path (n : Nat) : Walk 2 (start (n+1)) (goal (n+1)) 1 :=
  .move (valid_start _) (valid_goal _) (by rw [fixed_diff]; decide) (by rw [fixed_diff]; decide)

theorem Walk.zero_eq (w : Walk budget s t a) (ha : a = 0) : s = t := by
  induction w with
  | stay _ => rfl
  | move _ _ _ _ => contradiction
  | append _ _ ih1 ih2 => exact (ih1 (by omega)).trans (ih2 (by omega))

theorem shortest_atomic (n : Nat) :
    Walk 2 (start (n+1)) (goal (n+1)) 1 ∧
    ∀ a, Walk 2 (start (n+1)) (goal (n+1)) a → 1 ≤ a := by
  refine ⟨atomic_path n, ?_⟩
  intro a w
  cases a with
  | zero =>
    have h := w.zero_eq rfl
    simp [start, goal] at h
  | succ a => omega

end Staging
