import Std

/-!
A finite exploration bound for graph components.

Start with one discovered root and k pending edge slots. A probe consumes a slot.
An open edge to a new vertex doubles the quantity being tracked and can add up
to d slots. A closed edge adds none. Unneeded slots can always be discarded,
including those to vertices that have since been seen. There are n independent
coin flips available, with weights a for open and c for closed, and unused
flips pad the denominator. Thus z/(a+c)^n averages 2^(new vertices) excluding
the root. All displayed bounds are integer inequalities.

The embedding of an ordinary breadth-first exploration in this abstract
process is a separate mathematical argument in the report.
-/
namespace Frontier

inductive Law (a c d : Nat) : Nat → Nat → Nat → Prop where
  | stop (k n) : Law a c d k n ((a+c)^n)
  | discard {k j n z} : j ≤ k → Law a c d j n z → Law a c d k n z
  | probe {k n x y} : Law a c d (k+d) n x → Law a c d k n y →
      Law a c d (k+1) (n+1) (2*a*x + c*y)

/-- Potential r=u/v per slot, with c + 2 a r^d ≤ (a+c) r. -/
def Good (a c d u v : Nat) : Prop :=
  0 < v ∧ v ≤ u ∧ (2*a*u^d + c*v^d)*v ≤ (a+c)*u*v^d

theorem step {a c d u v k n x y : Nat} (ok : Good a c d u v)
    (hx : x*v^(k+d) ≤ (a+c)^n*u^(k+d))
    (hy : y*v^k ≤ (a+c)^n*u^k) :
    (2*a*x + c*y)*v^(k+1) ≤ (a+c)^(n+1)*u^(k+1) := by
  apply Nat.le_of_mul_le_mul_right (c := v^d) _ (Nat.pow_pos ok.1)
  calc
    _ = 2*a*v*(x*v^(k+d)) + c*v*v^d*(y*v^k) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.pow_succ, Nat.pow_add]
      congr 1 <;> ac_rfl
    _ ≤ 2*a*v*((a+c)^n*u^(k+d)) + c*v*v^d*((a+c)^n*u^k) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy)
    _ = ((a+c)^n*u^k)*((2*a*u^d + c*v^d)*v) := by
      rw [Nat.pow_add, Nat.add_mul, Nat.mul_add]
      congr 1 <;> ac_rfl
    _ ≤ ((a+c)^n*u^k)*((a+c)*u*v^d) := Nat.mul_le_mul_left _ ok.2.2
    _ = _ := by rw [Nat.pow_succ,Nat.pow_succ]; ac_rfl

theorem moment {a c d u v k n z : Nat} (ok : Good a c d u v)
    (H : Law a c d k n z) : z*v^k ≤ (a+c)^n*u^k := by
  induction H with
  | stop k n => exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ok.2.1 k)
  | @discard k j n z le _ ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul ih (Nat.pow_le_pow_left ok.2.1 b)
  | probe _ _ ih ij => exact step ok ih ij

theorem star (a c n : Nat) : Law a c 0 n n ((2*a+c)^n) := by
  induction n with
  | zero => exact .stop 0 0
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm,Nat.add_mul]
    exact .probe ih ih

theorem degree_three {a c : Nat} (low : 6*a ≤ c) : Good a c 2 3 2 := by
  refine ⟨by decide, by decide, ?_⟩
  simp only [Nat.reducePow]
  omega

theorem degree_three_bound {a c n z : Nat} (low : 6*a ≤ c) (H : Law a c 2 3 n z) :
    8*z ≤ 27*(a+c)^n := by
  have t := moment (degree_three low) H
  simpa only [Nat.mul_comm 8 z, Nat.mul_comm 27 _, Nat.reducePow,Nat.reduceAdd] using t

end Frontier
