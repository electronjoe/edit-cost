import EditCost.Scaling.Chain
import EditCost.Accessibility.Hybrid

/-!
# Full disclosure at a capped price on random chains

Every unknown block has one bit per vertex. A single whole submission costs
one and a rejected proposal names an incorrect block. Reading the true
value of any one block costs 2^h-1 (h positive). The successful submission is
paid once in addition to the extra cost G. The algebra also allows h=0.

The chain has n edges and N=n+1 vertices. For b=a+c > 0, edge openness is
independent with probability p=a/b. Normalize H a c h n by b^n to obtain
the expected optimal extra cost. The realized blocks are known to the editor.
-/
namespace Capped

open Chain

def takeCost (h w : Nat) := 2 ^ min w h - 1

def G (h : Nat) (es : List Bool) :=
  ((blocks es).map (takeCost h)).sum

theorem cost_min (h w : Nat) : takeCost h w = min (2^h - 1) (2^w - 1) := by
  unfold takeCost
  by_cases le : w ≤ h
  · rw [Nat.min_eq_left le,
      Nat.min_eq_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) le) 1)]
  · have ge : h ≤ w := by omega
    rw [Nat.min_eq_right ge,
      Nat.min_eq_left (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) ge) 1)]

theorem enumerate_list (xs : List Nat) :
    (Diagnostics.indices xs.length).map xs.get = xs := by
  apply List.ext_getElem
  · simp [Diagnostics.indices]
  · intro i hi hi'
    simp [Diagnostics.indices]

theorem price_pos {h : Nat} (pos : 0 < h) : 0 < 2^h - 1 := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) pos
  omega

/-- Exact minimum budget at every realized chain, allowing arbitrary
interleaving of direct access and name-only feedback. -/
theorem optimal (es : List Bool) (h : Nat) (pos : 0 < h) (n : Nat) :
    let w := (blocks es).get
    Hybrid.enough (g := fun i => Hybrid.shortcut
      (Hybrid.pureSite (Diagnostics.diagnostic (Fin (2^w i)) false))
      (2^h - 1) (price_pos pos)) 1
      (fun i x => x ∈ Diagnostics.indices (2^w i)) n ↔ 1 + G h es ≤ n := by
  dsimp only
  rw [Hybrid.widths (Diagnostics.indices _) (Diagnostics.indices_nodup _)
    (Diagnostics.indices_all _) (by decide)]
  unfold G Hybrid.total
  have eq := congrArg (List.map (takeCost h)) (enumerate_list (blocks es))
  rw [List.map_map] at eq
  rw [← eq]
  simp only [Nat.one_mul,Function.comp_def,cost_min]

/-- count d es is the number of blocks of length at least d+1. -/
def count (d : Nat) (es : List Bool) :=
  ((blocks es).map (fun w => if d < w then 1 else 0)).sum

def prefixLen (d : Nat) (es : List Bool) :=
  if lastLength es = d+1 then 1 else 0

theorem one_step (h w : Nat) : takeCost (h+1) w =
    takeCost h w + 2^h * (if h < w then 1 else 0) := by
  unfold takeCost
  by_cases lt : h < w
  · rw [if_pos lt, Nat.min_eq_right lt, Nat.min_eq_right (by omega),Nat.pow_succ,
      Nat.mul_one]
    have := Nat.pow_pos (a := 2) (n := h) (by decide)
    omega
  · rw [if_neg lt,Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
    simp

theorem capped_step (h : Nat) (es : List Bool) : G (h+1) es = G h es + 2^h * count h es := by
  unfold G count
  induction blocks es with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,one_step h x,Nat.mul_add]
    omega

theorem capped_zero (es : List Bool) : G 0 es = 0 := by
  unfold G
  induction blocks es with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp [takeCost]

theorem open_zero (es : List Bool) : count 0 (true :: es) = count 0 es := by
  unfold count blocks
  simp only [List.map_cons,List.sum_cons,finished,lastLength]
  have := last_pos es
  simp [this]

theorem closed_zero (es : List Bool) : count 0 (false :: es) = count 0 es + 1 := by
  unfold count blocks
  simp only [List.map_cons,List.sum_cons,finished,lastLength]
  simp only [show 0 < 1 by decide,↓reduceIte]
  omega

theorem open_succ (d : Nat) (es : List Bool) :
    count (d+1) (true :: es) = count (d+1) es + prefixLen d es := by
  unfold count blocks prefixLen
  simp only [List.map_cons,List.sum_cons,finished,lastLength]
  split <;> split <;> split <;> omega

theorem closed_succ (d : Nat) (es : List Bool) :
    count (d+1) (false :: es) = count (d+1) es := by
  unfold count blocks
  simp only [List.map_cons,List.sum_cons,finished,lastLength]
  rw [if_neg (by omega), Nat.zero_add]


def H (a c h n : Nat) := moment a c n (G h)
def M (a c d n : Nat) := moment a c n (count d)
def P (a c d n : Nat) := moment a c n (prefixLen d)

theorem h_zero (a c n : Nat) : H a c 0 n = 0 := by
  unfold H
  have hz := scale a c n 0 (fun _ => 1)
  simp only [Nat.zero_mul] at hz
  rw [show G 0 = (fun _ => 0) from funext capped_zero, hz]

theorem h_more (a c h n : Nat) :
    H a c (h+1) n = H a c h n + 2^h * M a c h n := by
  unfold H M
  rw [show G (h+1) = (fun es => G h es + 2^h * count h es) from funext (capped_step h),linear,scale]

theorem count_zero (a c n : Nat) :
    M a c 0 (n+1) = (a+c)*M a c 0 n + c*(a+c)^n := by
  unfold M
  rw [moment]
  simp only [open_zero,closed_zero,linear,scale,mass,Nat.mul_add,Nat.add_mul,Nat.add_assoc]

theorem count_step (a c d n : Nat) :
    M a c (d+1) (n+1) = (a+c)*M a c (d+1) n + a*P a c d n := by
  unfold M P
  rw [moment]
  simp only [open_succ,closed_succ,linear,scale,Nat.mul_add,Nat.add_mul]
  omega

theorem p_zero (a c n : Nat) : P a c 0 (n+1) = c * (a+c)^n := by
  unfold P
  rw [moment]
  have lt (es : List Bool) : lastLength es + 1 ≠ 0+1 := by have := last_pos es; omega
  simp only [prefixLen,lastLength,lt,↓reduceIte,Nat.mul_zero,Nat.zero_add]
  simpa only [Nat.mul_one,mass] using scale a c n c (fun _ => 1)

theorem p_step (a c d n : Nat) : P a c (d+1) (n+1) = a * P a c d n := by
  unfold P
  rw [moment]
  simp only [prefixLen,lastLength,show 1 ≠ d+1+1 by omega,↓reduceIte,
    Nat.add_right_cancel_iff,Nat.mul_zero,Nat.add_zero]
  exact scale a c n a _

theorem m_empty (a c d : Nat) : M a c (d+1) 0 = 0 := by
  simp [M,moment,count,blocks,finished,lastLength]

theorem p_empty (a c d : Nat) : P a c (d+1) 0 = 0 := by
  simp [P,moment,prefixLen,lastLength]

/-- Deleting the first d open edges required in a block gives a factor
a^d in the weighted count. This single-step identity is its induction. -/
theorem m_shift (a c d n : Nat) :
    M a c (d+1) (n+1) = a * M a c d n := by
  induction n generalizing d with
  | zero =>
    rw [count_step,m_empty,Nat.mul_zero,Nat.zero_add]
    cases d with
    | zero => rfl
    | succ d => rw [p_empty,m_empty]
  | succ n ih =>
    rw [count_step,ih]
    cases d with
    | zero =>
      rw [p_zero,count_zero,Nat.mul_add a]
      ac_rfl
    | succ d =>
      rw [p_step,count_step a c d n,Nat.mul_add a]
      ac_rfl

/-- The expected number of blocks in a chain with n edges is 1+n(1-p). -/
theorem m_base (a c n : Nat) :
    (a+c)*M a c 0 n = (a+c + n*c) * (a+c)^n := by
  induction n with
  | zero => simp [show M a c 0 0 = 1 from rfl]
  | succ n ih =>
    rw [count_zero,ih,Nat.pow_succ]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_comm,
      Nat.mul_left_comm,Nat.mul_assoc]
    omega

theorem m_above (a c d n : Nat) (lt : n < d) : M a c d n = 0 := by
  induction n generalizing d with
  | zero => cases d with
    | zero => omega
    | succ d => exact m_empty a c d
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d => rw [m_shift,ih _ (by omega),Nat.mul_zero]

theorem m_factor (a c d n : Nat) (le : d ≤ n) :
    M a c d n = a^d * M a c 0 (n-d) := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [m_shift, ih _ (by omega),Nat.pow_succ,Nat.succ_sub_succ_eq_sub]
      ac_rfl

theorem m_exact (a c d n : Nat) (le : d ≤ n) :
    (a+c)*M a c d n = a^d * ((a+c + (n-d)*c) * (a+c)^(n-d)) := by
  rw [m_factor a c d n le, Nat.mul_left_comm (a+c),m_base]


/-- A sum over indices 0,...,h-1. -/
def partialSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | h+1, t => partialSum h t + t h

/-- Normalize both sides by b^(n+1), with b=a+c. At d ≤ n the d-th
summand becomes (2p)^d (1+(n-d)(1-p)). No terms beyond the cap or chain
length contribute. This is valid including the formal zero cap. -/
theorem explicit (a c h n : Nat) :
    (a+c) * H a c h n =
      partialSum (min h (n+1)) (fun d =>
        (2*a)^d * ((a+c+(n-d)*c) * (a+c)^(n-d))) := by
  induction h with
  | zero => simp [h_zero,partialSum]
  | succ h ih =>
    rw [h_more,Nat.mul_add,ih]
    by_cases le : h ≤ n
    · rw [Nat.min_eq_left (Nat.le_succ_of_le le),Nat.min_eq_left (Nat.succ_le_succ le),
        partialSum,Nat.mul_left_comm (a+c),m_exact a c h n le,Nat.mul_pow,Nat.mul_assoc]
    · rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),
        m_above a c h n (by omega)]
      simp

/-- At fixed cap, a recurrence with one fewer vertex and one fewer
level left to pay for. -/
theorem recurrence (a c h n : Nat) :
    H a c (h+1) (n+1) = M a c 0 (n+1) + 2*a * H a c h n := by
  induction h with
  | zero => simp [h_more,h_zero]
  | succ h ih =>
    rw [h_more,ih,h_more a c h n,m_shift,Nat.pow_succ,Nat.mul_add (2*a)]
    ac_rfl

theorem m_critical (a n : Nat) :
    2 * M a a 0 n = (n+2) * (a+a)^n := by
  induction n with
  | zero => simp [show M a a 0 0 = 1 from rfl]
  | succ n ih =>
    rw [count_zero,Nat.pow_succ,Nat.mul_add 2,Nat.mul_left_comm 2 (a+a),ih]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.two_mul,Nat.mul_two,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    omega

theorem quadratic (a h n : Nat) (le : h ≤ n+1) :
    4 * H a a h n + h*h*(a+a)^n = h*(2*n+5)*(a+a)^n := by
  induction h generalizing n with
  | zero => simp [h_zero]
  | succ h ih =>
    cases n with
    | zero =>
      have eq : h = 0 := by omega
      rw [eq]
      rfl
    | succ n =>
      rw [recurrence, Nat.pow_succ]
      have e := congrArg (fun z : Nat => (a+a)*z) (ih n (by omega))
      have t := m_critical a (n+1)
      rw [Nat.pow_succ] at t
      dsimp only at e
      simp only [show (5:Nat) = 2+2+1 from rfl,show (4:Nat) = 2+2 from rfl,
        Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.two_mul,Nat.mul_two,
        Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at e t ⊢
      omega

/-- For N=n+1 vertices and 0 ≤ h ≤ N at p=1/2, the expectation of
the optimal extra cost is h (2N+3-h)/4. -/
theorem critical (a h n : Nat) (le : h ≤ n+1) :
    4 * H a a h n = h * (2*(n+1)+3-h) * (a+a)^n := by
  have t := quadratic a h n le
  have hs : 2*(n+1)+3-h+h = 2*n+5 := by omega
  rw [← hs,Nat.mul_add h,Nat.add_mul] at t
  omega


/-! ## All positive integer access and submission prices

For h=0 the base price is zero. Every real application of the editor
below still requires s and R to be strictly positive. Between consecutive
thresholds s(2^h−1) the cost is affine in the access price. -/

def bill (s R : Nat) (es : List Bool) :=
  ((blocks es).map fun w => min R (s * (2^w - 1))).sum

def B (a c s R n : Nat) := moment a c n (bill s R)

theorem priced (es : List Bool) (s R : Nat) (hs : 0 < s) (hp : 0 < R) (n : Nat) :
    let w := (blocks es).get
    Hybrid.enough (g := fun i => Hybrid.shortcut
      (Hybrid.pureSite (Diagnostics.diagnostic (Fin (2^w i)) false)) R hp) s
      (fun i x => x ∈ Diagnostics.indices (2^w i)) n ↔ s + bill s R es ≤ n := by
  dsimp only
  rw [Hybrid.widths (Diagnostics.indices _) (Diagnostics.indices_nodup _)
    (Diagnostics.indices_all _) hs]
  unfold bill Hybrid.total
  have eq := congrArg (List.map fun w => min R (s * (2^w - 1))) (enumerate_list (blocks es))
  rw [List.map_map] at eq
  rw [← eq]
  rfl

theorem affine_one (s h t w : Nat) (le : t ≤ s*2^h) :
    min (s * (2^h - 1) + t) (s * (2^w - 1)) =
      s * takeCost h w + t * (if h < w then 1 else 0) := by
  unfold takeCost
  by_cases lt : h < w
  · rw [if_pos lt,Nat.min_eq_right (Nat.le_of_lt lt),Nat.mul_one]
    have pw := Nat.pow_le_pow_right (n := 2) (by decide) lt
    rw [Nat.pow_succ] at pw
    have step := Nat.mul_le_mul_left s (show 2^h - 1 + 2^h ≤ 2^w-1 by omega)
    rw [Nat.mul_add] at step
    exact Nat.min_eq_left (by omega)
  · have ge : w ≤ h := by omega
    rw [if_neg lt,Nat.min_eq_left ge,Nat.mul_zero,Nat.add_zero]
    have := Nat.mul_le_mul_left s
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (n := 2) (by decide) ge) 1)
    exact Nat.min_eq_right (by omega)

theorem affine (s h t : Nat) (le : t ≤ s*2^h) (es : List Bool) :
    bill s (s * (2^h - 1) + t) es = s * G h es + t * count h es := by
  unfold bill G count
  induction blocks es with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,affine_one s h t x le,Nat.mul_add]
    omega

/-- The exact expectation for arbitrary integer prices follows from
`explicit` and `m_exact` (or `m_above` when the chain is shorter). -/
theorem interpolation (a c s h t n : Nat) (le : t ≤ s*2^h) :
    B a c s (s * (2^h - 1) + t) n = s * H a c h n + t * M a c h n := by
  unfold B H M
  rw [show bill s (s * (2^h - 1) + t) = (fun es => s * G h es + t * count h es)
    from funext (affine s h t le),linear,scale,scale]

/-- A one-unit increase in read price costs exactly the expected number
of blocks remaining beyond the threshold. This is optimal-policy cost. -/
theorem marginal (a c s h t n : Nat) (lt : t < s*2^h) :
    B a c s (s * (2^h - 1) + t + 1) n =
      B a c s (s * (2^h - 1) + t) n + M a c h n := by
  rw [Nat.add_assoc, interpolation a c s h (t+1) n lt,
    interpolation a c s h t n (Nat.le_of_lt lt),Nat.add_mul,Nat.one_mul,Nat.add_assoc]


/-- The half-open intervals used by the marginal theorem cover all prices. -/
theorem price_interval (s R : Nat) (hs : 0 < s) :
    ∃ h t : Nat, R = s * (2^h - 1) + t ∧ t < s*2^h := by
  induction R with
  | zero => exact ⟨0,0,by simp,by simpa using hs⟩
  | succ R ih =>
    obtain ⟨h,t,eq,lt⟩ := ih
    by_cases ok : t+1 < s*2^h
    · exact ⟨h,t+1,by omega,ok⟩
    · refine ⟨h+1,0,?_,Nat.mul_pos hs (Nat.pow_pos (by decide))⟩
      have pos := Nat.pow_pos (a := 2) (n := h) (by decide)
      have pow : 2^(h+1)-1 = 2^h-1 + 2^h := by rw [Nat.pow_succ];omega
      rw [pow,Nat.mul_add]
      omega

end Capped

