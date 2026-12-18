import Std

/-!
# A chain cut by diagnostic boundaries

A list of n Boolean edges represents n+1 vertices, numbered 0 (newest)
through n. A true edge joins the neighboring vertices into a single unresolved
diagnostic block. A false edge separates them. `rank` sums 2^length - 1
over blocks, the number of failures for single-block name-only feedback.
One final successful submission is additional.

`endpoint_identity` needs no probability model. `mass`, `rank_step` and
`power_step` then use integer-weighted independent edges with open weight a,
closed weight c, and denominator b = a+c. For b positive, divide the weighted
totals by b^n for expectations. `critical` gives the exact quadratic law.
-/

namespace Chain

def lastLength : List Bool → Nat
  | [] => 1
  | true :: es => lastLength es + 1
  | false :: _ => 1

def finished : List Bool → List Nat
  | [] => []
  | true :: es => finished es
  | false :: es => lastLength es :: finished es

def blocks (es : List Bool) := lastLength es :: finished es

def rank (es : List Bool) :=
  ((blocks es).map fun k => 2^k - 1).sum

def lastPower (es : List Bool) := 2^(lastLength es)

theorem last_pos (es : List Bool) : 0 < lastLength es := by
  cases es with
  | nil => decide
  | cons b es => cases b <;> simp [lastLength]

theorem rank_parts (es : List Bool) :
    rank es = (lastPower es - 1) + ((finished es).map fun k => 2^k - 1).sum := rfl

theorem open_power (es : List Bool) :
    lastPower (true :: es) = 2 * lastPower es := by
  simp [lastPower, lastLength, Nat.pow_succ, Nat.mul_comm]

theorem closed_power (es : List Bool) :
    lastPower (false :: es) = 2 := rfl

theorem open_rank (es : List Bool) :
    rank (true :: es) = rank es + lastPower es := by
  have hp : 0 < lastPower es := Nat.pow_pos (by decide)
  rw [rank_parts, open_power, finished, rank_parts es]
  omega

theorem closed_rank (es : List Bool) :
    rank (false :: es) = rank es + 1 := by
  rw [rank_parts, closed_power, finished, rank_parts es]
  simp only [List.map_cons,List.sum_cons,lastPower]
  omega

/-- Finite sum over 0,...,n-1 with the lower endpoint peeled off. -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + sumN n (fun i => f (i+1))

theorem sumN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n <;> simp_all [sumN]

theorem sumN_double (n : Nat) (f : Nat → Nat) :
    sumN n (fun i => f i * 2) = sumN n f * 2 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sumN, sumN, ih (fun i => f (i+1)), Nat.add_mul]

/-- Sum from vertex zero. The summation index k counts strict interior
vertices. Its partner is k+1, at distance k+1. -/
def fromZero (es : List Bool) :=
  sumN es.length fun k => if (es.take (k+1)).all id then 2^k else 0

theorem zero_open (es : List Bool) :
    fromZero (true :: es) = 1 + fromZero es * 2 := by
  unfold fromZero
  rw [List.length_cons, sumN, ← sumN_double]
  simp only [List.take_succ_cons,List.all_cons,id_eq,Bool.true_and,List.take_zero,
    List.all_nil,↓reduceIte,Nat.pow_zero,Nat.pow_succ]
  apply congrArg (1 + ·)
  apply congrArg (sumN es.length)
  funext i; split <;> rfl

theorem zero_closed (es : List Bool) : fromZero (false :: es) = 0 := by
  unfold fromZero
  simp only [List.take_succ_cons,List.all_cons,id_eq,Bool.false_and,Bool.false_eq_true,
    ↓reduceIte,sumN_zero]

theorem zero_power (es : List Bool) :
    2 * (fromZero es + 1) = lastPower es := by
  induction es with
  | nil => rfl
  | cons b es ih =>
    cases b with
    | false => rw [zero_closed, closed_power]
    | true => rw [zero_open,open_power]; omega

/-- Connected i,j with i<j means every edge between their positions is open.
The inner sum uses k=j-i-1, so i+k+1=j, and has n-i terms for n edges. -/
def connected (es : List Bool) (i j : Nat) : Bool :=
  ((es.drop i).take (j-i)).all id

def pairs (es : List Bool) :=
  sumN (es.length+1) (fun i => fromZero (es.drop i))

theorem pairs_explicit (es : List Bool) :
    pairs es = sumN (es.length+1) (fun i =>
      sumN (es.length-i) (fun k => if connected es i (i+k+1) then 2^k else 0)) := by
  unfold pairs fromZero connected
  have e (i k : Nat) : i+k+1-i = k+1 := by omega
  simp only [List.length_drop,e]

theorem pairs_cons (b : Bool) (es : List Bool) :
    pairs (b::es) = fromZero (b::es) + pairs es := by
  unfold pairs
  rw [List.length_cons,sumN]
  simp only [List.drop_zero,List.drop_succ_cons]

/-- Exact decomposition into singletons and within-block endpoint pairs.
No assumptions on how the boundaries were chosen. -/
theorem endpoint_identity (es : List Bool) :
    rank es = es.length + 1 + pairs es := by
  induction es with
  | nil => rfl
  | cons b es ih =>
    rw [pairs_cons,List.length_cons]
    cases b with
    | false => rw [closed_rank, zero_closed]; omega
    | true => rw [open_rank,zero_open]; have := zero_power es; omega

theorem deterministic_floor (es : List Bool) : es.length + 1 ≤ rank es := by
  rw [endpoint_identity]
  omega

/-- Whole-history weighted enumeration. Open weight a, closed weight c. -/
def moment (a c : Nat) : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | n+1, f => moment a c n (fun es => a * f (true :: es) + c * f (false :: es))

theorem linear (a c n : Nat) (f g : List Bool → Nat) :
    moment a c n (fun es => f es + g es) = moment a c n f + moment a c n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [moment, moment, moment, ← ih]
    apply congrArg (moment a c n)
    funext es
    simp only [Nat.mul_add]
    omega

theorem scale (a c n k : Nat) (f : List Bool → Nat) :
    moment a c n (fun es => k * f es) = k * moment a c n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [moment, moment, ← ih]
    apply congrArg (moment a c n)
    funext es
    simp only [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem mass (a c n : Nat) :
    moment a c n (fun _ => 1) = (a+c)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [moment,linear,scale,scale,ih,Nat.pow_succ,Nat.mul_comm _ (a+c),Nat.add_mul]

def F (a c n : Nat) := moment a c n rank
def L (a c n : Nat) := moment a c n lastPower

theorem rank_step (a c n : Nat) :
    F a c (n+1) = (a+c)*F a c n + a*L a c n + c*(a+c)^n := by
  unfold F L
  rw [moment]
  simp only [open_rank,closed_rank]
  rw [linear,scale,scale,linear,linear,mass]
  simp only [Nat.mul_add,Nat.add_mul]
  omega

theorem power_step (a c n : Nat) :
    L a c (n+1) = 2*a*L a c n + 2*c*(a+c)^n := by
  unfold L
  rw [moment]
  simp only [open_power,closed_power]
  rw [linear,scale,scale,scale]
  have two : moment a c n (fun _ => 2) = 2 * (a+c)^n := by
    simpa only [Nat.mul_one, mass] using scale a c n 2 (fun _ => 1)
  rw [two]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem initial (a c : Nat) : F a c 0 = 1 ∧ L a c 0 = 2 := ⟨rfl,rfl⟩

theorem critical_power (a n : Nat) :
    L a a n = (n+2)*(a+a)^n := by
  induction n with
  | zero => simp only [(initial a a).2,Nat.pow_zero,Nat.mul_one,Nat.zero_add]
  | succ n ih =>
    rw [power_step,ih,Nat.pow_succ]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.two_mul,Nat.mul_two,
      Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    omega

/-- At p=1/2 and N=n+1 vertices, expected rank is N(N+3)/4. -/
theorem critical (a n : Nat) :
    4 * F a a n = (n+1)*(n+4)*(a+a)^n := by
  induction n with
  | zero => simp [(initial a a).1]
  | succ n ih =>
    rw [rank_step,critical_power, Nat.pow_succ]
    have h := congrArg (fun x : Nat => (a+a)*x) ih
    change (a+a)*(4*F a a n) = (a+a)*((n+1)*(n+4)*(a+a)^n) at h
    simp only [show (4:Nat) = 2+2 from rfl, Nat.add_mul,Nat.mul_add,Nat.one_mul,
      Nat.mul_one,Nat.two_mul,Nat.mul_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at h ⊢
    omega


theorem power_identity (a c n : Nat) :
    a*L a c n + 2*c*(a+c)^n = c*L a c n + 2*a*(2*a)^n := by
  induction n with
  | zero =>
    rw [(initial a c).2,Nat.pow_zero,Nat.pow_zero]
    simp only [Nat.mul_one,Nat.two_mul,Nat.mul_two]
    omega
  | succ n ih =>
    rw [power_step,Nat.pow_succ,Nat.pow_succ]
    have h := congrArg (fun x : Nat => 2*a*x) ih
    dsimp only at h
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.two_mul,Nat.mul_two,
      Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at h ⊢
    omega

/-- Exact finite formula with all subtractions cleared. With b=a+c and
signed d=a-c in ordinary arithmetic, this says
d² F_n = 2a² (2a)^n + (d² - 2a² - cdn)b^n.
Use the separate critical theorem when d=0. -/
theorem rank_identity (a c n : Nat) :
    (a*a+c*c)*F a c n + (2*a*a+c*a*n+2*a*c)*(a+c)^n =
    2*a*c*F a c n + 2*a*a*(2*a)^n + (a*a+c*c+c*c*n)*(a+c)^n := by
  induction n with
  | zero =>
    rw [(initial a c).1,Nat.pow_zero,Nat.pow_zero]
    simp only [Nat.mul_one,Nat.two_mul,Nat.mul_two,Nat.mul_zero]
    omega
  | succ n ih =>
    rw [rank_step,Nat.pow_succ,Nat.pow_succ]
    have h := congrArg (fun x : Nat => (a+c)*x) ih
    have ah := congrArg (fun x : Nat => a*a*x) (power_identity a c n)
    have ch := congrArg (fun x : Nat => c*a*x) (power_identity a c n)
    dsimp only at h ah ch
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.two_mul,Nat.mul_two,
      Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at h ah ch ⊢
    omega


theorem power_floor (a c n : Nat) : (a+c)^n ≤ L a c n := by
  induction n with
  | zero => rw [(initial a c).2,Nat.pow_zero]; decide
  | succ n ih =>
    rw [power_step,Nat.pow_succ,Nat.mul_comm _ (a+c),Nat.add_mul]
    have := Nat.mul_le_mul_left a ih
    simp only [Nat.two_mul,Nat.add_mul]
    omega

theorem linear_floor (a c n : Nat) : (n+1)*(a+c)^n ≤ F a c n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [rank_step,Nat.pow_succ]
    have h := Nat.mul_le_mul_left (a+c) ih
    have l := Nat.mul_le_mul_left a (power_floor a c n)
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,
      Nat.mul_left_comm,Nat.mul_comm] at h l ⊢
    omega

theorem exponential_floor (a c n : Nat) : (2*a)^n ≤ F a c n := by
  have aux (k : Nat) : 2*(2*a)^k ≤ L a c k := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [power_step,Nat.pow_succ]
      have := Nat.mul_le_mul_left (2*a) ih
      simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at this ⊢
      omega
  cases n with
  | zero => exact Nat.le_refl _
  | succ n =>
    rw [rank_step,Nat.pow_succ]
    have := Nat.mul_le_mul_left a (aux n)
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at this ⊢
    omega

/-- Below the threshold and b>0, E[F] ≤ (n+1)c/(c-a). -/
theorem subcritical (a c n : Nat) (lt : a < c) :
    (c-a)*F a c n ≤ c*(n+1)*(a+c)^n := by
  induction n with
  | zero => simp [(initial a c).1]
  | succ n ih =>
    have aux : (c-a)*L a c n ≤ 2*c*(a+c)^n := by
      have h := power_identity a c n
      have e := congrArg (fun x : Nat => x * L a c n) (Nat.sub_add_cancel (Nat.le_of_lt lt))
      dsimp only at e
      rw [Nat.add_mul] at e
      omega
    rw [rank_step,Nat.pow_succ]
    have h := Nat.mul_le_mul_left (a+c) ih
    have l := Nat.mul_le_mul_left a aux
    have e := congrArg (fun x : Nat => x*(c*(a+c)^n)) (Nat.sub_add_cancel (Nat.le_of_lt lt))
    dsimp only at e
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.two_mul,Nat.mul_two,
      Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at h l e ⊢
    omega

/-- Above the threshold, E[F] ≤ (2a²/(a-c)²)(2a/b)^n. -/
theorem supercritical (a c n : Nat) (lt : c < a) :
    (a-c)^2*F a c n ≤ 2*a*a*(2*a)^n := by
  have sq : (a-c)^2 + 2*a*c = a*a+c*c := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
    rw [hk, Nat.add_sub_cancel_left, Nat.pow_two]
    simp only [Nat.add_mul,Nat.mul_add,Nat.two_mul,Nat.mul_two,Nat.mul_assoc,
      Nat.mul_left_comm,Nat.mul_comm]
    omega
  have h := rank_identity a c n
  have e := congrArg (fun x : Nat => x * F a c n) sq
  dsimp only at e
  rw [Nat.add_mul] at e
  have tail : (a*a+c*c+c*c*n)*(a+c)^n ≤ (2*a*a+c*a*n+2*a*c)*(a+c)^n := by
    apply Nat.mul_le_mul_right
    have := Nat.mul_le_mul (Nat.le_of_lt lt) (Nat.le_of_lt lt)
    have := Nat.mul_le_mul_right n (Nat.mul_le_mul_left c (Nat.le_of_lt lt))
    simp only [Nat.two_mul,Nat.add_mul]
    omega
  omega

end Chain
