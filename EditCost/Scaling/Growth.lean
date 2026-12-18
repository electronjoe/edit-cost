import Std

/-!
# A growing dependency tree with interface boundaries

Index n counts additions after a single root. The current size is N = n+1.
Each arriving module picks one of N existing modules and a fair bit. Only a
propagating bit on an edge to a relevant parent adds a relevant module. If k
are relevant, exactly k of the 2N choices increment k. We work with the
resulting transition counts, with no analytic or probability library.
"total n f" is the sum of f(k) over histories, so expectations are ratios to
"mass n". Costs k and 2^k represent different observation models.
-/
namespace Growth

abbrev Payoff := Nat → Nat

def next (N : Nat) (f : Payoff) (k : Nat) :=
  (2*N-k) * f k + k * f (k+1)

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
def reads (n : Nat) := total n id
def tests (n : Nat) := total n (fun k => 2^k)

theorem mass_step (n : Nat) : mass (n+1) = 2*(n+1) * mass n := by
  unfold mass
  rw [total, ← scale]
  apply same
  intro k _ hi
  simp only [next, Nat.mul_one]
  omega

theorem mass_pos (n : Nat) : 0 < mass n := by
  induction n with
  | zero => exact Nat.lt_succ_self 0
  | succ n ih => rw [mass_step]; exact Nat.mul_pos (by omega) ih

theorem reads_step (n : Nat) : reads (n+1) = (2*(n+1)+1) * reads n := by
  unfold reads
  rw [total, ← scale]
  apply same
  intro k _ hi
  change (2*(n+1)-k)*k + k*(k+1) = (2*(n+1)+1)*k
  rw [Nat.mul_comm k (k+1), ← Nat.add_mul]
  congr 1
  omega

/-- The boundary coefficient equals the total number of relevant nodes. -/
private def left (N : Nat) (f : Payoff) (k : Nat) := (2*N-k)*f k
private def right (N : Nat) (f : Payoff) (k : Nat) := 2*(N-k)*f (k+1)
private def aux (N : Nat) (f : Payoff) (k : Nat) :=
  (2*(N+1)-k)*f k + (k-1)*f (k+1)

private theorem intertwine (N k : Nat) (lo : 1 ≤ k) (hi : k ≤ N) (f : Payoff) :
    next N (left (N+1) f) k + right N (aux N f) k =
    left N (aux N f) k + next N (right (N+1) f) k := by
  have a : k * (2*(N+1)-(k+1)) + 2*(N-k)*(2*(N+1)-(k+1)) =
      (2*N-k)*(k-1) + (2*N-k)*(2*(N+1-k)) := by
    rw [← Nat.add_mul, ← Nat.mul_add]
    congr 1 <;> omega
  have b : 2*(N-k)*(k+1-1) = k*(2*(N+1-(k+1))) := by
    simp only [Nat.add_sub_add_right, Nat.add_sub_cancel, Nat.mul_comm k]
  unfold next left right aux
  simp only [Nat.mul_add, ← Nat.mul_assoc, b]
  have eq := congrArg (· * f (k+1)) a
  simp only [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc] at eq
  omega

/-- A discrete summation identity for *every* payoff. Shifting the live-node
count by one converts a weighted sum to a boundary term plus another sum. -/
private theorem shift (n : Nat) (f : Payoff) :
    total n (left (n+1) f) = reads n * f 1 + total n (right (n+1) f) := by
  induction n generalizing f with
  | zero => simp [total, reads, left, right]
  | succ n ih =>
    have h := same n (f := fun k =>
        next (n+1) (left (n+1+1) f) k + right (n+1) (aux (n+1) f) k)
      (g := fun k => left (n+1) (aux (n+1) f) k + next (n+1) (right (n+1+1) f) k)
      (fun k lo hi => intertwine (n+1) k lo hi f)
    rw [plus, plus, ih] at h
    have a : reads n * aux (n+1) f 1 = reads (n+1) * f 1 := by
      rw [reads_step]
      simp only [aux, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      rw [Nat.mul_left_comm]
      rw [Nat.mul_assoc]
      have hs : 2 * (n+1+1) - 1 = 2 * (n+1) + 1 := by omega
      rw [hs]
    rw [a] at h
    simp only [total]
    omega

/-- The key moment recurrence, in integer counts. Divide by mass (n+1)
to get 3 E[2^K'] = 4 E[2^K] + E[K]/(n+1). -/
theorem tests_step (n : Nat) :
    3 * tests (n+1) = 8*(n+1) * tests n + 2 * reads n := by
  let f : Payoff := fun k => 2^k
  have point : ∀ k, 1 ≤ k → k ≤ n+1 →
      3 * next (n+1) f k + right (n+1) f k =
      8*(n+1) * f k + left (n+1) f k := by
    intro k _ hi
    have hf : f (k+1) = 2 * f k := Nat.pow_succ'
    unfold next left right
    rw [hf, ← Nat.mul_assoc k 2, ← Nat.mul_assoc (2*_) 2,
      ← Nat.add_mul, ← Nat.mul_assoc, ← Nat.add_mul, ← Nat.add_mul]
    congr 1
    omega
  have h := same n (f := fun k => 3 * next (n+1) f k + right (n+1) f k)
    (g := fun k => 8*(n+1) * f k + left (n+1) f k) point
  rw [plus, plus, scale, scale, shift, show f 1 = 2 from rfl, Nat.mul_comm (reads n)] at h
  change 3 * total n (next (n+1) f) = 8*(n+1) * total n f + 2 * reads n
  omega

theorem reads_cap (n : Nat) : reads n ≤ (n+1) * mass n := by
  unfold reads mass
  rw [← scale]
  apply mono
  intro k _ hi
  simpa using hi

/-- If N=n+1, then 2*(4/3)^n ≤ E[2^K] ≤ 3*(4/3)^n - 1. -/
theorem exponential (n : Nat) :
    4^n * (2 * mass n) ≤ 3^n * tests n ∧
    3^n * (tests n + mass n) ≤ 4^n * (3 * mass n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have upper : 3 * (tests (n+1) + mass (n+1)) ≤ 8*(n+1) * (tests n + mass n) := by
      rw [Nat.mul_add, tests_step, mass_step, Nat.mul_add (8*_) (tests n)]
      have c := reads_cap n
      rw [Nat.mul_assoc 8, Nat.mul_assoc 8, Nat.mul_assoc 2 (n+1)]
      omega
    constructor
    · calc
        _ = 8*(n+1) * (4^n * (2 * mass n)) := by
          rw [mass_step, Nat.pow_succ, show 8 = 4*2 from rfl]
          ac_rfl
        _ ≤ 8*(n+1) * (3^n * tests n) := Nat.mul_le_mul_left _ ih.1
        _ = 3^n * (8*(n+1) * tests n) := by ac_rfl
        _ ≤ 3^(n+1) * tests (n+1) := by
          rw [Nat.pow_succ, Nat.mul_assoc (3^n) 3, tests_step]
          exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    · calc
        _ = 3^n * (3 * (tests (n+1) + mass (n+1))) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ 3^n * (8*(n+1) * (tests n + mass n)) := Nat.mul_le_mul_left _ upper
        _ = 8*(n+1) * (3^n * (tests n + mass n)) := by ac_rfl
        _ ≤ 8*(n+1) * (4^n * (3 * mass n)) := Nat.mul_le_mul_left _ ih.2
        _ = 4^(n+1) * (3 * mass (n+1)) := by
          rw [mass_step, Nat.pow_succ, show 8 = 4*2 from rfl]
          ac_rfl

/-- For N=n+1, sqrt(N) ≤ E[K] ≤ sqrt(2N−1). These are bounds on
the square of the mean, not the second moment. -/
theorem root_bounds (n : Nat) :
    (n+1) * (mass n)^2 ≤ (reads n)^2 ∧
    (reads n)^2 ≤ (2*n+1) * (mass n)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [mass_step, reads_step, Nat.mul_pow _ (mass n), Nat.mul_pow _ (reads n)]
    let N := n+1
    have a : (N+1) * (2*N)^2 ≤ (2*N+1)^2 * N := by
      simp only [show 2*N = N+N by omega, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul,
        Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      omega
    have b : (2*N+1)^2 * (2*n+1) ≤ (2*N+1) * (2*N)^2 := by
      rw [Nat.pow_two, Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      unfold N
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul,
        Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      omega
    constructor
    · rw [← Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right _ a)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ih.1
    · apply Nat.le_trans (Nat.mul_le_mul_left _ ih.2)
      rw [← Nat.mul_assoc, ← Nat.mul_assoc (2*(n+1)+1) ((2*(n+1))^2)]
      exact Nat.mul_le_mul_right _ b

/-! ## Distribution and quantile bounds -/

def atom (j k : Nat) : Nat := if k = j then 1 else 0
def weight (n j : Nat) := total n (atom j)
def below (n t : Nat) := total n (fun k => if k ≤ t then 1 else 0)
def above (n t : Nat) := total n (fun k => if t ≤ k then 1 else 0)

private theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  simpa using scale n 0 id

private theorem shift_atom (n j : Nat) :
    (2*(n+1)-(j+1))*weight n (j+1) =
    reads n * atom (j+1) 1 + (2*((n+1)-j))*weight n j := by
  unfold weight
  rw [← scale, ← scale]
  have l : total n (fun k => (2*(n+1)-(j+1)) * atom (j+1) k) =
      total n (left (n+1) (atom (j+1))) := by
    apply same
    intro k _ _
    by_cases e : k = j+1
    · subst k; rfl
    · simp [atom, left, e]
  rw [l, shift]
  congr 1
  apply same
  intro k _ _
  by_cases e : k = j
  · simp [atom, right, e]
  · simp [atom, right, e]

theorem first_weight (n : Nat) : (2*n+1) * weight n 1 = reads n := by
  have z : weight n 0 = 0 := by
    apply Eq.trans _ (total_zero n)
    unfold weight
    apply same
    intro k lo _
    simp [atom, show k ≠ 0 by omega]
  have h := shift_atom n 0
  rw [z, show atom 1 1 = 1 by rfl, Nat.mul_one, Nat.mul_zero,
      Nat.add_zero, show 2*(n+1)-(0+1) = 2*n+1 by omega] at h
  exact h

theorem weight_step (n j : Nat) (pos : 1 ≤ j) :
    (2*(n+1)-(j+1))*weight n (j+1) = 2*((n+1)-j)*weight n j := by
  have h := shift_atom n j
  simpa [atom, show j ≠ 0 by omega] using h

theorem weight_le_first (n j : Nat) (pos : 1 ≤ j) :
    weight n j ≤ weight n 1 := by
  by_cases hi : j ≤ n+1
  · induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = 0
      · subst j; exact Nat.le_refl _
      apply Nat.le_trans _ (ih (by omega) (by omega))
      apply Nat.le_of_mul_le_mul_left (c := 2*(n+1)-(j+1)) _ (by omega)
      rw [weight_step n j (by omega)]
      exact Nat.mul_le_mul_right _ (by omega)
  · have z : weight n j = 0 := by
      apply Eq.trans _ (total_zero n)
      unfold weight
      apply same
      intro k _ bound
      simp [atom, show k ≠ j by omega]
    rw [z]
    exact Nat.zero_le _

/-- Dividing by mass, P[K ≤ t] ≤ t E[K]/(2N−1). -/
theorem lower_tail (n t : Nat) :
    (2*n+1)*below n t ≤ t*reads n := by
  induction t with
  | zero =>
    have z : below n 0 = 0 := by
      apply Eq.trans _ (total_zero n)
      unfold below
      apply same
      intro k lo _
      simp [show ¬ k ≤ 0 by omega]
    simp [z]
  | succ t ih =>
    have step : below n (t+1) = below n t + weight n (t+1) := by
      unfold below weight
      rw [← plus]
      apply same
      intro k _ _
      unfold atom
      split <;> split <;> split <;> omega
    rw [step, Nat.mul_add, Nat.succ_mul t]
    apply Nat.add_le_add ih
    rw [← first_weight]
    exact Nat.mul_le_mul_left _ (weight_le_first n _ (by omega))

/-- Dividing by mass, P[K ≥ t] ≤ E[K]/t for t positive. -/
theorem upper_tail (n t : Nat) : t*above n t ≤ reads n := by
  unfold above reads
  rw [← scale]
  apply mono
  intro k _ _
  split <;> simp_all

end Growth
