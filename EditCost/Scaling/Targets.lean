import EditCost.Scaling.TwoParents

/-!
# Uniformly choosing the feature target

Sum over every birth time of the target and over all histories of
the two-parent kernel. On extending an old history each old target
evolves by the same kernel as the root. The new target has no later
dependents yet, so it contributes f(1) once per extended history.
No independence between different targets in the same graph is assumed.
-/
namespace Targets
open TwoParents

def across : Nat → Payoff → Nat
  | 0, f => f 1
  | n+1, f => across n (next (n+1) f) + mass (n+1) * f 1

theorem same (n : Nat) {f g : Payoff}
    (h : ∀ k, 1 ≤ k → k ≤ n+1 → f k = g k) : across n f = across n g := by
  induction n generalizing f g with
  | zero => exact h 1 (by decide) (by decide)
  | succ n ih =>
    rw [across, across, h 1 (by omega) (by omega)]
    congr 1
    apply ih
    intro k lo hi
    rw [next, next, h k lo (by omega), h (k+1) (by omega) (by omega)]

theorem plus (n : Nat) (f g : Payoff) :
    across n (fun k => f k + g k) = across n f + across n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have a : next (n+1) (fun k => f k + g k) =
        fun k => next (n+1) f k + next (n+1) g k := by
      funext k
      simp only [next, Nat.mul_add]
      omega
    rw [across, a, ih, across, across, Nat.mul_add (mass _)]
    omega

theorem scale (n c : Nat) (f : Payoff) :
    across n (fun k => c * f k) = c * across n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have a : next (n+1) (fun k => c * f k) =
        fun k => c * next (n+1) f k := by
      funext k
      simp only [next, Nat.mul_add, Nat.mul_left_comm c]
    rw [across, a, ih, across, Nat.mul_add c, Nat.mul_left_comm c (mass _)]

theorem size (n : Nat) : across n (fun _ => 1) = (n+1)*mass n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a : next (n+1) (fun _ => 1) = (fun _ => choices (n+1) * 1) := by
      funext k
      have := hit_le (n+1) k
      simp only [next, Nat.mul_one]
      omega
    rw [across, a, scale, ih, Nat.mul_one, Nat.succ_mul (n+1), mass_step,
        Nat.mul_left_comm (choices _)]

def over (t k : Nat) := if t < k then 1 else 0
def tail (n t : Nat) := across n (over t)

theorem zero_tail (n : Nat) : tail n 0 = (n+1)*mass n := by
  rw [tail, ← size]
  apply same
  intro k lo _
  simp [over, show 0 < k by omega]

theorem step (n t : Nat) :
    tail (n+1) (t+1) = (choices (n+1)-hit (n+1) (t+1))*tail n (t+1) +
      hit (n+1) (t+1)*tail n t := by
  unfold tail
  rw [across, show over (t+1) 1 = 0 by simp [over], Nat.mul_zero, Nat.add_zero,
      ← scale, ← scale, ← plus]
  apply same
  intro k lo hi
  have a := hit_le (n+1) k
  have b := hit_le (n+1) (t+1)
  unfold next over
  by_cases e : k = t+1
  · subst k; simp
  · split <;> split <;> split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

private theorem mix (N A B m h z r d : Nat) (capH : h ≤ m)
    (a : 20*A ≤ r*N*z) (b : 20*B ≤ (r+d)*N*z) (drift : h*d*N ≤ r*m) :
    20*((m-h)*A+h*B) ≤ r*(N+1)*(m*z) := by
  calc
    _ = (m-h)*(20*A) + h*(20*B) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ (m-h)*(r*N*z) + h*((r+d)*N*z) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ b)
    _ = m*(r*N*z) + h*d*N*z := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add h, ← Nat.add_assoc, ← Nat.add_mul,
          Nat.sub_add_cancel capH]
      ac_rfl
    _ ≤ m*(r*N*z) + r*m*z := Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ drift)
    _ = _ := by rw [Nat.mul_succ r, Nat.add_mul]; ac_rfl

theorem at_least_two (n : Nat) : 20*tail n 1 ≤ 12*(n+1)*mass n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [step, zero_tail, mass_step]
    apply mix _ _ _ _ _ _ _ 8 (hit_le ..) ih
    · rw [Nat.mul_assoc]; exact Nat.le_refl _
    · rw [hit_formula _ 1 (by omega)]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 8
        (show 3 * (8*(n+1)-3*1)*1 ≤ 24*(n+1) by omega)))
      unfold choices
      rw [Nat.pow_two]
      rw [show 24 = 3*8 from rfl, show 12 = 3*4 from rfl, show 8 = 2*4 from rfl]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      exact Nat.le_refl _

/-- At most 45 percent of graph-target pairs have three or more
live modules, counting the edited module itself. -/
theorem at_least_three (n : Nat) : 20*tail n 2 ≤ 9*(n+1)*mass n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [step, mass_step]
    apply mix _ _ _ _ _ _ _ 3 (hit_le ..) ih (at_least_two n)
    by_cases h : 2 ≤ n+1
    · rw [hit_formula _ 2 h]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 3
        (show 3 * (8*(n+1)-3*2)*2 ≤ 48*(n+1) by omega)))
      unfold choices
      rw [Nat.pow_two, show 48 = 3*(4*4) from rfl, show 9 = 3*3 from rfl]
      exact Nat.le_of_eq (by ac_rfl)
    · have : n = 0 := by omega
      subst n
      decide

end Targets
