import EditCost.Scaling.Growth
import EditCost.Information.Context
import EditCost.Scaling.Targets

/-!
# The graph and the editor in one statement

For each observed graph, k is its known live count. This file lifts the
per-k optimal budgets to distributions. It separates a one-bit feature with
opaque behavior from a growing compatibility patch with limited information.

The least sufficient budget is a function of k. The editor can therefore
adapt to each graph without improving on the conditional optimum. All
counts are unnormalized, with the normalization stated in each docstring.
-/
namespace Bridge

open PatchContext (Plan World wins exactMatch)

def Fits (b t k : Nat) : Prop :=
  ∃ plan : Plan (World k) (World k) b t, ∀ w, wins exactMatch plan w = true

theorem fits_iff (b j k : Nat) : Fits b (2^j) k ↔ k ≤ b+j := by
  unfold Fits
  rw [PatchContext.guaranteed_iff, ← Nat.pow_add, Nat.add_comm j b]
  exact Nat.pow_le_pow_iff_right (by decide : 1 < 2)

/-- The minimum worst-case number of proposals equals 2^(k−b), using
truncated subtraction. Even with b>k, an answer still counts once. -/
theorem exact_proposals (b k t : Nat) : Fits b t k ↔ 2^(k-b) ≤ t := by
  by_cases h : b ≤ k
  · exact PatchContext.residual_exponent k b t h
  unfold Fits
  rw [PatchContext.guaranteed_iff, Nat.sub_eq_zero_of_le (by omega : k ≤ b), Nat.pow_zero]
  cases t with
  | zero =>
    have : 0 < 2^k := Nat.pow_pos (by decide)
    simp [Nat.ne_of_gt this]
  | succ t =>
    have a := Nat.pow_le_pow_right (n := 2) (by decide) (show k ≤ b by omega)
    rw [Nat.succ_mul]
    omega

def affordable (b j k : Nat) : Nat := if k ≤ b+j then 1 else 0

theorem affordable_spec (b j k : Nat) :
    affordable b j k = 1 ↔ Fits b (2^j) k := by
  rw [fits_iff]
  simp [affordable]

/-- With no source bits the proposal threshold happens to equal the number
of tests in the separate single-bit, isolated-conflict problem. -/
theorem test_spec (j k : Nat) :
    affordable 0 j k = 1 ↔
      ∃ e : Behavior.Editor k 1, Behavior.Correct e ∧ ∀ w, Behavior.cost e w ≤ 2^j := by
  rw [Behavior.one_at_a_time, Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  simp [affordable]

/-- Divide by 8*N*mass. With b source bits and 2^j proposals, at most
9(b+j)/(8N) of two-parent root histories permit a guaranteed solution. -/
theorem root_budget (n b j : Nat) :
    8*(n+1)*TwoParents.total n (affordable b j) ≤ 9*(b+j)*TwoParents.mass n :=
  TwoParents.lower_tail n (b+j)

/-- At most 45 percent of uniform graph-target pairs cannot guarantee
success with four proposals, even when b=0. -/
theorem uniform_budget (n : Nat) :
    20*Targets.across n (fun k => 1 - affordable 0 2 k) ≤ 9*(n+1)*TwoParents.mass n := by
  have eq : (fun k => 1 - affordable 0 2 k) = Targets.over 2 := by
    funext k
    simp only [Targets.over, affordable, Nat.zero_add]
    split <;> split <;> omega
  rw [eq]
  exact Targets.at_least_three n

/-- One-parent model. Multiply the expected optimal proposal count by
2^b and it is at least 2*(4/3)^(N−1). -/
theorem mean_proposals (n b : Nat) :
    4^n * (2 * Growth.mass n) ≤ 3^n * (2^b * Growth.total n (fun k => 2^(k-b))) := by
  apply Nat.le_trans (Growth.exponential n).1
  apply Nat.mul_le_mul_left
  rw [← Growth.scale]
  unfold Growth.tests
  apply Growth.mono
  intro k _ _
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Bridge
