import EditCost.Foundations.Behavior

/-!
# Two parents and a 3/4 chance of transmission on each edge

Given N existing modules, sample two independent (parent, label) pairs
with replacement. Each label is uniform on four values, three of which
pass relevance. With k relevant modules, 4N−3k pairs fail to transmit.
The new module remains irrelevant iff both pairs fail. This file works
directly with the multiplicities in that transition kernel.

A finite-size bound holds simultaneously for all thresholds t:
P[K ≤ t] ≤ 9t/(8N). This controls typical instances even when very
rare instances might dominate a mean. Index n means N = n+1.
-/
namespace TwoParents

def choices (N : Nat) := (4*N)^2
def hit (N k : Nat) := choices N - (4*N-3*k)^2

theorem hit_le (N k : Nat) : hit N k ≤ choices N := Nat.sub_le ..

theorem hit_formula (N t : Nat) (h : t ≤ N) :
    hit N t = (3 * (8*N - 3*t)) * t := by
  let r := 4*N-3*t
  have e : 4*N = r + 3*t := by unfold r; omega
  have a : 8*N - 3*t = r + r + 3*t := by unfold r; omega
  unfold hit choices
  change (4*N)^2 - r^2 = _
  rw [e, a, Nat.pow_two, Nat.pow_two, Nat.sub_eq_iff_eq_add
    (by exact Nat.mul_le_mul (by omega) (by omega))]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- At thresholds below 8(N+1)/9 the probability of advancing
from the boundary t is at least t/(N+1). -/
theorem advance (N t : Nat) (pos : 1 ≤ N) (h : 9*t < 8*(N+1)) :
    choices N * t ≤ (N+1) * hit N t := by
  rw [hit_formula N t (by omega), ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  have b := Nat.mul_le_mul_left (N+1)
    (show 16*N ≤ 3*(8*N-3*t) + 8 by omega)
  rw [Nat.mul_add] at b
  unfold choices
  have e : 4*N*(4*N) = N*(16*N) := by rw [show 16 = 4*4 from rfl]; ac_rfl
  rw [Nat.pow_two, e]
  rw [Nat.succ_mul N (16*N)] at b
  omega

abbrev Payoff := Nat → Nat

def next (N : Nat) (f : Payoff) (k : Nat) :=
  (choices N - hit N k) * f k + hit N k * f (k+1)

def total : Nat → Payoff → Nat
  | 0, f => f 1
  | n+1, f => total n (next (n+1) f)

theorem mono (n : Nat) {f g : Payoff}
    (h : ∀ k, 1 ≤ k → k ≤ n+1 → f k ≤ g k) : total n f ≤ total n g := by
  induction n generalizing f g with
  | zero => exact h 1 (by decide) (by decide)
  | succ n ih =>
    apply ih
    intro k lo hi
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h k lo (by omega)))
      (Nat.mul_le_mul_left _ (h (k+1) (by omega) (by omega)))

theorem same (n : Nat) {f g : Payoff}
    (h : ∀ k, 1 ≤ k → k ≤ n+1 → f k = g k) : total n f = total n g :=
  Nat.le_antisymm (mono n fun k a b => Nat.le_of_eq (h k a b))
    (mono n fun k a b => Nat.le_of_eq (h k a b).symm)

theorem plus (n : Nat) (f g : Payoff) :
    total n (fun k => f k + g k) = total n f + total n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [total, ← ih]
    apply same
    intro k _ _
    simp only [next, Nat.mul_add]
    omega

theorem scale (n c : Nat) (f : Payoff) :
    total n (fun k => c * f k) = c * total n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ← ih]
    apply same
    intro k _ _
    simp only [next, Nat.mul_add, Nat.mul_left_comm c]

def mass (n : Nat) := total n (fun _ => 1)
def indicator (t k : Nat) := if k ≤ t then 1 else 0
def below (n t : Nat) := total n (indicator t)

theorem mass_step (n : Nat) : mass (n+1) = choices (n+1) * mass n := by
  unfold mass
  rw [total, ← scale]
  apply same
  intro k _ _
  have := hit_le (n+1) k
  simp only [next, Nat.mul_one]
  omega

theorem mass_pos (n : Nat) : 0 < mass n := by
  induction n with
  | zero => exact Nat.lt_succ_self 0
  | succ n ih =>
    rw [mass_step]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) ih

theorem below_zero (n : Nat) : below n 0 = 0 := by
  have hz : total n (fun _ => 0) = 0 := by simpa using scale n 0 id
  apply Eq.trans _ hz
  unfold below
  apply same
  intro k lo _
  simp [indicator,show ¬ k ≤ 0 by omega]

theorem cap (n t : Nat) : below n t ≤ mass n := by
  apply mono
  intro k _ _
  unfold indicator
  split <;> omega

theorem below_step (n t : Nat) :
    below (n+1) (t+1) = (choices (n+1)-hit (n+1) (t+1)) * below n (t+1) +
      hit (n+1) (t+1) * below n t := by
  unfold below
  rw [total, ← scale, ← scale, ← plus]
  apply same
  intro k lo hi
  have a := hit_le (n+1) k
  have b := hit_le (n+1) (t+1)
  by_cases eq : k = t+1
  · subst k; simp [next, indicator]
  · by_cases e : k ≤ t
    · simp only [next, indicator, e, show k ≤ t+1 by omega, show k+1 ≤ t+1 by omega,
        if_true, Nat.mul_one]
      omega
    · simp [next, indicator, e, show ¬ k ≤ t+1 by omega]


private theorem barrier (N t m w y z : Nat) (capW : w ≤ m)
    (adv : m * (t+1) ≤ (N+1) * w)
    (hy : 8*N*y ≤ 9*(t+1)*z)
    (x : Nat) (hb : 8*N*x ≤ 9*t*z) (pos : 1 ≤ N) :
    8*(N+1)*((m-w)*y+w*x) ≤ 9*(t+1)*(m*z) := by
  have core : (N+1)*((m-w)*(t+1)+w*t) ≤ N*((t+1)*m) := by
    have h : (m-w)*(t+1)+w*t+w = m*(t+1) := by
      rw [Nat.add_assoc, ← Nat.mul_succ, ← Nat.add_mul, Nat.sub_add_cancel capW]
    have l := congrArg ((N+1)*·) h
    dsimp only at l
    rw [Nat.mul_add (N+1) _ w, Nat.succ_mul N (m*(t+1)), Nat.mul_comm m (t+1)] at l
    rw [Nat.mul_comm m (t+1)] at adv
    omega
  apply Nat.le_of_mul_le_mul_left (c := N) _ pos
  calc
    _ = (N+1)*((m-w)*(8*N*y) + w*(8*N*x)) := by
      rw [Nat.mul_add (8*_), Nat.mul_add N, Nat.mul_add (N+1)]; ac_rfl
    _ ≤ (N+1)*((m-w)*(9*(t+1)*z) + w*(9*t*z)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hy) (Nat.mul_le_mul_left _ hb))
    _ = 9*z*((N+1)*((m-w)*(t+1)+w*t)) := by
      rw [Nat.mul_add (N+1), Nat.mul_add (N+1), Nat.mul_add (9*z)]; ac_rfl
    _ ≤ 9*z*(N*((t+1)*m)) := Nat.mul_le_mul_left _ core
    _ = _ := by ac_rfl

/-- A finite lower tail bound, including all integer rounding cases. -/
theorem lower_tail (n t : Nat) : 8*(n+1)*below n t ≤ 9*t*mass n := by
  induction n generalizing t with
  | zero =>
    cases t with
    | zero => decide
    | succ t =>
      simp [below, mass, total, indicator]
      omega
  | succ n ih =>
    by_cases high : 8*(n+1+1) ≤ 9*t
    · exact Nat.mul_le_mul high (cap _ _)
    cases t with
    | zero => simp [below_zero]
    | succ t =>
      rw [below_step, mass_step]
      exact barrier (n+1) t _ _ _ _ (hit_le ..) (advance _ _ (by omega) (by omega))
        (ih (t+1)) _ (ih t) (by omega)

/-- Any editor family correct on every clean or single-conflict instance
has probability at most 9t/(8N) of using at most 2^t probes on clean input. -/
theorem small_budget (n t : Nat) (e : (k : Nat) → Behavior.Editor k 1)
    (hc : ∀ k, Behavior.Correct (e k)) :
    8*(n+1)*total n (fun k => if Behavior.cost (e k) none ≤ 2^t then 1 else 0) ≤
      9*t*mass n := by
  apply Nat.le_trans _ (lower_tail n t)
  apply Nat.mul_le_mul_left
  unfold below
  apply mono
  intro k lo hi
  split
  · rename_i h
    have a := Behavior.clean_lower _ (hc k)
    rw [Nat.mul_one] at a
    have b : k ≤ t := by
      apply Decidable.byContradiction
      intro bad
      have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show t+1 ≤ k by omega)
      rw [Nat.pow_succ] at hpow
      have hp : 0 < 2^t := Nat.pow_pos (by decide)
      omega
    simp [indicator, b]
  · exact Nat.zero_le _

end TwoParents
