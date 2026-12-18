import EditCost.Feedback.Diagnostics

/-!
# Priced reads interleaved with diagnostic submissions

The hidden target is fixed. Its feasible values form a Cartesian product.
The editor can read one component or submit a full proposal at each step.
When a proposal is wrong, the validator names any one wrong component and
sends any permitted message about it. Observations can also be nondeterministic.
The editor wins only by submitting a correct proposal.

`direct_sum` proves an exact minimax theorem. The mandatory successful
submission is paid once. All other cost equals the sum of the actual optimal
local costs, with no assumed rank certificate for a local game. The local
games can themselves interleave reads and failed proposals. Neither a
finite domain nor a unique reply is required. Costs are positive integers.
-/
namespace Hybrid

structure Site where
  Value : Type
  Read : Type
  Answer : Type
  Msg : Type
  price : Read → Nat
  paid : ∀ r, 0 < price r
  sees : Value → Read → Answer → Prop
  available : ∀ x r, ∃ d, sees x r d
  error : Value → Value → Msg → Prop
  honest : ∀ x q, (∃ d, error x q d) ↔ x ≠ q

abbrev Range (g : Site) := g.Value → Prop

variable {c : Site}

def live (X : Range c) := ∃ x, X x

def readSet (X : Range c) (r : c.Read) (d : c.Answer) : Range c :=
  fun x => X x ∧ c.sees x r d

def badSet (X : Range c) (q : c.Value) (d : c.Msg) : Range c :=
  fun x => X x ∧ c.error x q d

/-- A finite local policy. A correct final choice is free locally.
The whole editor separately pays for the successful submission.
A successor is required only when some fixed target allows the answer. -/
inductive Local (c : Site) (s : Nat) : Range c → Nat → Prop where
  | read {X n} (r : c.Read) : c.price r ≤ n →
      (∀ d, live (readSet X r d) → Local c s (readSet X r d) (n - c.price r)) →
      Local c s X n
  | submit {X n} (q : c.Value) :
      (∀ d, live (badSet X q d) → s ≤ n) →
      (∀ d, live (badSet X q d) → Local c s (badSet X q d) (n - s)) →
      Local c s X n

variable {s : Nat} {X : Range c} {n m : Nat}

theorem Local.mono (p : Local c s X n) (le : n ≤ m) : Local c s X m := by
  induction p generalizing m with
  | read r cost _ ih =>
    exact .read r (by omega) fun d h => ih d h (by omega)
  | submit q cost _ ih =>
    exact .submit q (fun d h => Nat.le_trans (cost d h) le) fun d h => ih d h (by omega)

theorem Local.narrow (p : Local c s X n) {Y : Range c} (sub : ∀ x, Y x → X x) :
    Local c s Y n := by
  induction p generalizing Y with
  | read r cost _ ih =>
    refine .read r cost ?_
    rintro d ⟨x,hx,ok⟩
    exact ih d ⟨x,sub x hx,ok⟩ (fun y h => ⟨sub y h.1,h.2⟩)
  | submit q cost _ ih =>
    refine .submit q ?_ ?_
    · rintro d ⟨x,hx,ok⟩
      exact cost d ⟨x,sub x hx,ok⟩
    · rintro d ⟨x,hx,ok⟩
      exact ih d ⟨x,sub x hx,ok⟩ (fun y h => ⟨sub y h.1,h.2⟩)

def Floor (s : Nat) (X : Range c) (k : Nat) :=
  ∀ m, Local c s X m → k ≤ m

def Opt (s : Nat) (X : Range c) (k : Nat) :=
  Local c s X k ∧ Floor s X k

/-- Every solved instance has a least budget. -/
theorem minimum (p : Local c s X n) : ∃ k, Opt s X k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ Local c s X m
    · obtain ⟨m,lt,ok⟩ := h
      exact ih m lt ok
    · exact ⟨n,p,fun m hm => Nat.le_of_not_lt (fun lt => h ⟨m,lt,hm⟩)⟩

/-- A read admits a response that spends at most its price of a lower bound.
The response must preserve some fixed possible target. -/
theorem read_resist (h : Floor s X n) (r : c.Read) (hx : live X) :
    ∃ d, live (readSet X r d) ∧ Floor s (readSet X r d) (n - c.price r) := by
  by_cases le : n ≤ c.price r
  · obtain ⟨x,ok⟩ := hx
    obtain ⟨d,hd⟩ := c.available x r
    exact ⟨d,⟨x,ok,hd⟩,fun m _ => by omega⟩
  · apply Classical.byContradiction
    intro no
    have cheaper : Local c s X (n-1) := by
      refine .read r (by omega) ?_
      intro d yes
      apply Classical.byContradiction
      intro fails
      refine no ⟨d,yes,?_⟩
      intro m good
      exact Nat.le_of_not_lt (fun lt => fails (good.mono (by omega)))
    have := h _ cheaper
    omega

theorem error_resist (h : Floor s X n) (q : c.Value) (positive : 0 < n) :
    ∃ d, live (badSet X q d) ∧ Floor s (badSet X q d) (n-s) := by
  apply Classical.byContradiction
  intro no
  have cheaper : Local c s X (n-1) := by
    refine .submit q ?_ ?_
    · intro d yes
      apply Nat.le_of_not_lt
      intro lt
      exact no ⟨d,yes,fun m _ => by omega⟩
    · intro d yes
      apply Classical.byContradiction
      intro fails
      refine no ⟨d,yes,?_⟩
      intro m good
      exact Nat.le_of_not_lt (fun lt => fails (good.mono (by omega)))
  have := h _ cheaper
  omega


variable {ι : Type} {g : ι → Site}

abbrev Patch (g : ι → Site) := (i : ι) → (g i).Value
abbrev Box (g : ι → Site) := (i : ι) → Range (g i)
abbrev Cost (ι : Type) := ι → Nat

def Inside (B : Box g) (x : Patch g) := ∀ i, B i (x i)
def Live (B : Box g) := ∀ i, live (B i)

/-- A single adaptive editor, allowed to interleave reads and proposals. -/
inductive Agent (g : ι → Site) where
  | stop : Agent g
  | read (i : ι) (r : (g i).Read) (next : (g i).Answer → Agent g) : Agent g
  | submit (q : Patch g) (next : (i : ι) → (g i).Msg → Agent g) : Agent g

/-- Charge the last success separately. Before then, a read consumes its price
and a failed proposal consumes s. Every possible response must be handled. -/
def wins (s : Nat) : Agent g → Nat → Patch g → Prop
  | .stop, _, _ => False
  | .read i r next, n, x =>
    (g i).price r ≤ n ∧
      ∀ d, (g i).sees (x i) r d → wins s (next d) (n - (g i).price r) x
  | .submit q next, n, x =>
    ∀ i d, (g i).error (x i) (q i) d → s ≤ n ∧ wins s (next i d) (n-s) x

theorem terminal (x q : Patch g) :
    (∀ i d, ¬ (g i).error (x i) (q i) d) ↔ x = q := by
  constructor
  · intro h
    funext i
    apply Classical.byContradiction
    intro ne
    obtain ⟨d,hd⟩ := ((g i).honest _ _).mpr ne
    exact h i d hd
  · rintro rfl i d h
    exact ((g i).honest _ _).mp ⟨d,h⟩ rfl

def enough (s : Nat) (B : Box g) (n : Nat) :=
  s ≤ n ∧ ∃ P : Agent g, ∀ x, Inside B x → wins s P (n-s) x

def total (is : List ι) (b : Cost ι) := (is.map b).sum

theorem has_positive {is : List ι} {b : Cost ι} (pos : 0 < total is b) :
    ∃ i, i ∈ is ∧ 0 < b i := by
  induction is with
  | nil => simp [total] at pos
  | cons i is ih =>
    change 0 < b i + total is b at pos
    by_cases h : 0 < b i
    · exact ⟨i,.head _,h⟩
    · obtain ⟨j,hj,h⟩ := ih (by omega)
      exact ⟨j,.tail _ hj,h⟩

theorem below_sum {is : List ι} (b : Cost ι) (i : ι) (mem : i ∈ is) :
    b i ≤ total is b := by
  induction is with
  | nil => simp at mem
  | cons j is ih =>
    change b i ≤ b j + total is b
    rcases List.mem_cons.mp mem with h | h
    · subst j; omega
    · have := ih h; omega

section Updates
variable [DecidableEq ι] {F : ι → Type}

def put (a : ∀ i, F i) (i : ι) (u : F i) (j : ι) : F j :=
  if e : i = j then e ▸ u else a j

@[simp] theorem put_self (a : ∀ i, F i) (i : ι) (u : F i) :
    put a i u i = u := by simp [put]

theorem put_other (a : ∀ i, F i) (i : ι) (u : F i) (j : ι) (ne : i ≠ j) :
    put a i u j = a j := by simp [put,ne]

theorem sum_put (is : List ι) (nd : is.Nodup) (b : Cost ι) (i : ι) (k : Nat)
    (hi : i ∈ is) :
    total is (put b i k) + b i = total is b + k := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp nd
    change put b i k j + total is (put b i k) + b i = b j + total is b + k
    by_cases e : i = j
    · subst j
      have eq : total is (put b i k) = total is b := by
        exact congrArg List.sum (List.map_congr_left fun u hu => put_other _ _ _ _ (by
          rintro rfl
          contradiction))
      rw [eq, put_self]
      omega
    · rw [put_other _ _ _ j e]
      have := ih hnd ((List.mem_cons.mp hi).resolve_left e)
      omega

theorem inside_put (B : Box g) (i : ι) (p : Range (g i)) (x : Patch g) :
    Inside (put B i p) x ↔ p (x i) ∧ ∀ j, i ≠ j → B j (x j) := by
  constructor
  · intro h
    constructor
    · simpa using h i
    · intro j ne
      have := h j
      rw [put_other _ _ _ _ ne] at this
      exact this
  · rintro ⟨hp,h⟩ j
    by_cases e : i = j
    · subst j; simpa using hp
    · rw [put_other _ _ _ _ e]
      exact h j e

theorem restrict_put (B : Box g) (i : ι) (p : Range (g i)) (x : Patch g)
    (sub : ∀ v, p v → B i v) (mem : Inside (put B i p) x) :
    Inside B x ∧ p (x i) := by
  obtain ⟨hp,h⟩ := (inside_put B i p x).mp mem
  refine ⟨?_,hp⟩
  intro j
  by_cases e : i = j
  · subst j
    exact sub _ hp
  · exact h j e

theorem live_put {B : Box g} (h : Live B) (i : ι) {p : Range (g i)} (hp : live p) :
    Live (put B i p) := by
  intro j
  by_cases e : i = j
  · subst j; simpa using hp
  · rw [put_other _ _ _ _ e]
    exact h j

theorem lift_put {B : Box g} {b : Cost ι} (P : (i : ι) → Range (g i) → Nat → Prop)
    (h : ∀ j, P j (B j) (b j)) (i : ι) {p : Range (g i)} {k : Nat} (hp : P i p k) :
    ∀ j, P j (put B i p j) (put b i k j) := by
  intro j
  by_cases e : i = j
  · subst j; simpa using hp
  · rw [put_other _ _ _ _ e, put_other _ _ _ _ e]
    exact h j

end Updates


/-- Lower bound for *arbitrary* trees. The product of surviving possible
target sets stays nonempty at every step of the adversary argument. -/
theorem lower (is : List ι) (nd : is.Nodup) (all : ∀ i, i ∈ is)
    (P : Agent g) (B : Box g) (h : Live B) (b : Cost ι)
    (floor : ∀ i, Floor s (B i) (b i))
    (budget : ∀ x, Inside B x → wins s P n x) :
    total is b ≤ n := by
  classical
  induction P generalizing B b n with
  | stop =>
    exact False.elim (budget (fun i => Classical.choose (h i))
      (fun i => Classical.choose_spec (h i)))
  | read i r next ih =>
    obtain ⟨d,yes,low⟩ := read_resist (floor i) r (h i)
    have cost : (g i).price r ≤ n := (budget (fun j => Classical.choose (h j))
      (fun j => Classical.choose_spec (h j))).1
    have lb : total is (put b i (b i - (g i).price r)) ≤ n - (g i).price r := by
      apply ih d (put B i (readSet (B i) r d)) (live_put h i yes) _
        (lift_put (fun _ => Floor s) floor i low)
      intro x mem
      obtain ⟨old,_,reply⟩ := restrict_put B i (readSet (B i) r d) x (fun _ t => t.1) mem
      exact (budget x old).2 d reply
    have := sum_put is nd b i (b i - (g i).price r) (all i)
    omega
  | submit q next ih =>
    by_cases pos : 0 < total is b
    · obtain ⟨i,hi,positive⟩ := has_positive pos
      obtain ⟨d,yes,low⟩ := error_resist (floor i) (q i) positive
      have sub := live_put h i yes
      have step : ∀ x, Inside (put B i (badSet (B i) (q i) d)) x →
          s ≤ n ∧ wins s (next i d) (n - s) x := by
        intro x mem
        obtain ⟨old,_,reply⟩ :=
          restrict_put B i (badSet (B i) (q i) d) x (fun _ t => t.1) mem
        exact budget x old i d reply
      have cost := (step (fun j => Classical.choose (sub j))
        (fun j => Classical.choose_spec (sub j))).1
      have lb := ih i d _ sub _ (lift_put (fun _ => Floor s) floor i low)
        (fun x mem => (step x mem).2)
      have := sum_put is nd b i (b i - s) hi
      omega
    · omega

def wantsRead (s : Nat) (X : Range c) (k : Nat) (r : c.Read) :=
  c.price r ≤ k ∧
    ∀ d, live (readSet X r d) → Local c s (readSet X r d) (k - c.price r)

def wantsSubmit (s : Nat) (X : Range c) (k : Nat) (q : c.Value) :=
  ∀ d, live (badSet X q d) → s ≤ k ∧ Local c s (badSet X q d) (k - s)

theorem either_move (ready : Local c s X n) :
    (∃ r, wantsRead s X n r) ∨ ∃ q, wantsSubmit s X n q := by
  cases ready with
  | read r cost rec => exact .inl ⟨r,cost,rec⟩
  | submit q cost rec => exact .inr ⟨q,fun d h => ⟨cost d h,rec d h⟩⟩

/-- Combine local plans. Make a read if some local plan begins with one.
Otherwise submit one proposal assembled from the local proposals. -/
theorem upper (is : List ι) (nd : is.Nodup) (all : ∀ i, i ∈ is) (paid : 0 < s)
    (B : Box g) (b : Cost ι) (ready : ∀ i, Local (g i) s (B i) (b i))
    (lim : total is b ≤ n) :
    ∃ P : Agent g, ∀ x, Inside B x → wins s P n x := by
  classical
  induction n using Nat.strongRecOn generalizing B b with
  | ind n ih =>
    by_cases reads : ∃ i r, wantsRead s (B i) (b i) r
    · obtain ⟨i,r,cost,rec⟩ := reads
      have paidr := (g i).paid r
      have le := below_sum b i (all i)
      have child : ∀ d, ∃ P : Agent g, ∀ x, Inside (put B i (readSet (B i) r d)) x →
          wins s P (n-(g i).price r) x := by
        intro d
        by_cases yes : live (readSet (B i) r d)
        · have := sum_put is nd b i (b i - (g i).price r) (all i)
          exact ih _ (by omega) _ _ (lift_put (fun j => Local (g j) s) ready i (rec d yes))
            (by omega)
        · refine ⟨.stop,?_⟩
          intro x mem
          exact False.elim (yes ⟨x i,((inside_put _ _ _ _).mp mem).1⟩)
      refine ⟨.read i r (fun d => Classical.choose (child d)),?_⟩
      intro x mem
      refine ⟨by omega,?_⟩
      intro d reply
      exact Classical.choose_spec (child d) x
        ((inside_put _ _ _ _).mpr ⟨⟨mem i,reply⟩,fun j _ => mem j⟩)
    · have opts : ∀ i, ∃ q, wantsSubmit s (B i) (b i) q := by
        intro i
        exact (either_move (ready i)).resolve_left (fun h => reads ⟨i,h⟩)
      let q : Patch g := fun i => Classical.choose (opts i)
      have child : ∀ i d, ∃ P : Agent g, ∀ x, Inside (put B i (badSet (B i) (q i) d)) x →
          s ≤ n ∧ wins s P (n-s) x := by
        intro i d
        by_cases yes : live (badSet (B i) (q i) d)
        · obtain ⟨cost,rec⟩ := Classical.choose_spec (opts i) d yes
          have le := below_sum b i (all i)
          have := sum_put is nd b i (b i - s) (all i)
          obtain ⟨P,ok⟩ := ih (n-s) (by omega) _ _
            (lift_put (fun j => Local (g j) s) ready i rec) (by omega)
          exact ⟨P,fun x mem => ⟨by omega,ok x mem⟩⟩
        · refine ⟨.stop,?_⟩
          intro x mem
          exact False.elim (yes ⟨x i,((inside_put _ _ _ _).mp mem).1⟩)
      refine ⟨.submit q (fun i d => Classical.choose (child i d)),?_⟩
      intro x mem i d reply
      exact Classical.choose_spec (child i d) x
        ((inside_put _ _ _ _).mpr ⟨⟨mem i,reply⟩,fun j _ => mem j⟩)


/-- If a budget suffices globally, every local optimum exists. This handles
potentially unsolvable local tasks by truncating their lower bound at n+1. -/
theorem extract (is : List ι) (nd : is.Nodup) (all : ∀ i, i ∈ is)
    (B : Box g) (h : Live B) (ok : enough s B n) :
    ∃ b : Cost ι, (∀ i, Opt s (B i) (b i)) ∧ s + total is b ≤ n := by
  classical
  obtain ⟨le,P,hP⟩ := ok
  have aux : ∀ i, ∃ k, Floor s (B i) k ∧ (k ≤ n → Local (g i) s (B i) k) := by
    intro i
    by_cases ex : ∃ m, Local (g i) s (B i) m
    · obtain ⟨m,ok⟩ := ex
      obtain ⟨k,ready,low⟩ := minimum ok
      exact ⟨k,low,fun _ => ready⟩
    · exact ⟨n+1,fun m p => False.elim (ex ⟨m,p⟩),fun bad => False.elim (by omega)⟩
  let b : Cost ι := fun i => Classical.choose (aux i)
  have floor : ∀ i, Floor s (B i) (b i) := fun i => (Classical.choose_spec (aux i)).1
  have lb := lower is nd all P B h b floor hP
  refine ⟨b,?_,by omega⟩
  intro i
  have le := below_sum b i (all i)
  have small : b i ≤ n := by omega
  exact ⟨(Classical.choose_spec (aux i)).2 small, floor i⟩

theorem direct_sum (is : List ι) (nd : is.Nodup) (all : ∀ i, i ∈ is) (paid : 0 < s)
    (B : Box g) (h : Live B) (n : Nat) :
    enough s B n ↔ ∃ b : Cost ι, (∀ i, Opt s (B i) (b i)) ∧ s + total is b ≤ n := by
  constructor
  · exact extract is nd all B h
  · rintro ⟨b,ready,le⟩
    exact ⟨by omega,upper is nd all paid B b (fun i => (ready i).1) (by omega)⟩

theorem evaluate (is : List ι) (nd : is.Nodup) (all : ∀ i, i ∈ is) (paid : 0 < s)
    (B : Box g) (h : Live B) (b : Cost ι) (opt : ∀ i, Opt s (B i) (b i)) (n : Nat) :
    enough s B n ↔ s + total is b ≤ n := by
  constructor
  · rintro ⟨le,P,hP⟩
    have := lower is nd all P B h b (fun i => (opt i).2) hP
    omega
  · intro le
    exact (direct_sum is nd all paid B h n).mpr ⟨b,opt,le⟩

/-! ## A perfect shortcut for any local game -/

theorem known (q : c.Value) (one : ∀ x, X x → x = q) : Local c s X n := by
  have none : ∀ d, ¬ live (badSet X q d) := by
    rintro d ⟨x,hx,hd⟩
    exact (c.honest _ _).mp ⟨d,hd⟩ (one x hx)
  exact .submit q (fun d h => False.elim (none d h)) fun d h => False.elim (none d h)

/-- Add a direct observation of the local target, at price R. -/
def shortcut (c : Site) (R : Nat) (hp : 0 < R) : Site where
  Value := c.Value
  Read := Option c.Read
  Answer := Sum c.Answer c.Value
  Msg := c.Msg
  price r := match r with
    | some t => c.price t
    | none => R
  paid := by
    rintro (_|r)
    · exact hp
    · exact c.paid r
  sees x r d := match r,d with
    | some t,.inl a => c.sees x t a
    | none,.inr y => x = y
    | _,_ => False
  available := by
    intro x
    rintro (_|r)
    · exact ⟨.inr x,rfl⟩
    · obtain ⟨d,hd⟩ := c.available x r
      exact ⟨.inl d,hd⟩
  error := c.error
  honest := c.honest

variable {R : Nat}

theorem short_ready (hp : 0 < R) (X : Range c) : Local (shortcut c R hp) s X R := by
  refine .read none (Nat.le_refl _) ?_
  rintro (a|y) h
  · obtain ⟨x,_,bad⟩ := h
    exact False.elim bad
  · exact known y fun _ h => h.2

theorem short_lift (p : Local c s X n) (hp : 0 < R) :
    Local (shortcut c R hp) s X n := by
  induction p with
  | read r cost _ ih =>
    refine .read (some r) cost ?_
    rintro (a|y) h
    · exact ih a h
    · obtain ⟨x,_,bad⟩ := h
      exact False.elim bad
  | submit q cost _ ih => exact .submit q cost ih

theorem short_strip (hp : 0 < R) {X : Range (shortcut c R hp)} (p : Local (shortcut c R hp) s X n)
    (small : n < R) : Local c s X n := by
  induction p with
  | read r cost _ ih =>
    cases r with
    | none => exact False.elim ((Nat.not_le_of_lt small) cost)
    | some t =>
      refine .read t cost ?_
      intro a h
      exact ih (.inl a) h (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small)
  | submit q cost _ ih =>
    exact .submit q cost fun d h => ih d h (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small)

/-- A full-price direct read cannot combine with prior adaptive actions
on the same coordinate to beat the cheaper of two stand-alone optima. -/
theorem short_opt (hp : 0 < R) (opt : Opt s X n) :
    Opt (c := shortcut c R hp) s X (min R n) := by
  constructor
  · by_cases le : R ≤ n
    · rw [Nat.min_eq_left le]
      exact short_ready hp X
    · rw [Nat.min_eq_right (by omega)]
      exact short_lift opt.1 hp
  · intro m p
    by_cases sm : m < R
    · have := opt.2 m (short_strip hp p sm)
      omega
    · omega


/-! ## Instantiation by certified feedback rules from round two -/

/-- Any previously certified pure feedback game, with no reads yet. -/
def pureSite (a : Diagnostics.Channel) : Site where
  Value := a.Value
  Msg := a.Message
  Read := Empty
  Answer := Empty
  price := Empty.elim
  paid := fun r => nomatch r
  sees := fun _ r => nomatch r
  available := fun _ r => nomatch r
  error := a.reply
  honest := a.truthful

theorem pure_upper (a : Diagnostics.Channel) (z : a.State) (s : Nat) :
    Local (pureSite a) s (a.possible z) (s * a.rank z) := by
  suffices ∀ k, ∀ y, a.rank y = k → Local (pureSite a) s (a.possible y) (s * k) from
    this _ _ rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro y eq
    refine .submit (a.pick y) ?_ ?_
    · rintro d ⟨x,hx,hd⟩
      have lt := (a.progress y x d hx hd).2
      exact Nat.le_mul_of_pos_right _ (by omega)
    · rintro d ⟨x,hx,hd⟩
      have lt := (a.progress y x d hx hd).2
      have ok := ih _ (Nat.lt_of_lt_of_eq lt eq) _ rfl
      have le := Nat.mul_le_mul_left s (show a.rank (a.after y d) + 1 ≤ k by omega)
      rw [Nat.mul_add,Nat.mul_one] at le
      refine (ok.mono (by omega)).narrow ?_
      intro t h
      exact (a.progress y t d h.1 h.2).1

theorem pure_lower (a : Diagnostics.Channel) {Y : Range (pureSite a)}
    (p : Local (pureSite a) s Y n) (z : a.State) (sub : ∀ x, a.possible z x → Y x) :
    s * a.rank z ≤ n := by
  induction p generalizing z with
  | read r => exact Empty.elim r
  | @submit Y n q cost _ ih =>
    by_cases pos : 0 < a.rank z
    · obtain ⟨d,u,large,ok⟩ := a.resist z q pos
      have mem : ∀ x, a.possible u x → badSet Y q d x :=
        fun x h => ⟨sub x (ok x h).1, (ok x h).2⟩
      have yes : live (badSet Y q d) := ⟨a.pick u,mem _ (a.live u)⟩
      have le := cost d yes
      have rec := ih d yes u mem
      have := Nat.mul_le_mul_left s large
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
    · rw [show a.rank z = 0 by omega, Nat.mul_zero]
      omega

theorem pure_opt (a : Diagnostics.Channel) (z : a.State) (s : Nat) :
    Opt (c := pureSite a) s (a.possible z) (s * a.rank z) :=
  ⟨pure_upper a z s,fun _ p => pure_lower a p z (fun _ h => h)⟩

/-- Exact tradeoff with access to each local target at arbitrary price. -/
theorem certified (is : List ι) (nd : is.Nodup) (all : ∀ i, i ∈ is) (paid : 0 < s)
    (a : ι → Diagnostics.Channel) (z : (i : ι) → (a i).State)
    (price : ι → Nat) (hp : ∀ i, 0 < price i) (n : Nat) :
    enough (g := fun i => shortcut (pureSite (a i)) (price i) (hp i)) s
      (fun i => (a i).possible (z i)) n ↔
      s + total is (fun i => min (price i) (s * (a i).rank (z i))) ≤ n := by
  apply evaluate is nd all paid
  · intro i
    exact ⟨(a i).pick (z i),(a i).live (z i)⟩
  · exact fun i => short_opt (hp i) (pure_opt (a i) (z i) s)

/-- Heterogeneous residual alternatives and local diagnostic strength.
The name-only cost before success is s*(alternatives-1). A correction
costs s if uncertainty remains, and zero if already known.
A direct read caps either term at that site's own access price. -/
theorem blocks (is : List ι) (nd : is.Nodup) (all : ∀ i, i ∈ is) (paid : 0 < s)
    (A : ι → Type) [∀ i, DecidableEq (A i)] (correct : ι → Bool)
    (z : (i : ι) → Diagnostics.Pool (A i))
    (price : ι → Nat) (hp : ∀ i, 0 < price i) (n : Nat) :
    enough (g := fun i => shortcut (pureSite (Diagnostics.diagnostic (A i) (correct i)))
      (price i) (hp i)) s (fun i x => x ∈ (z i).values) n ↔
      s + total is (fun i => min (price i)
        (s * Diagnostics.charge (correct i) (z i).values.length)) ≤ n :=
  certified is nd all paid (fun i => Diagnostics.diagnostic (A i) (correct i)) z price hp n

/-- Entire blocks with w(i) binary choices each and a name-only validator. -/
theorem widths (is : List ι) (nd : is.Nodup) (all : ∀ i, i ∈ is) (paid : 0 < s)
    (w : ι → Nat) (price : ι → Nat) (hp : ∀ i, 0 < price i) (n : Nat) :
    enough (g := fun i => shortcut (pureSite (Diagnostics.diagnostic (Fin (2^w i)) false))
      (price i) (hp i)) s
      (fun i x => x ∈ Diagnostics.indices (2^w i)) n ↔
      s + total is (fun i => min (price i) (s * (2^w i - 1))) ≤ n := by
  have h := blocks is nd all paid (fun i => Fin (2^w i)) (fun _ => false)
    (fun i => Diagnostics.fullPool (2^w i) (Nat.pow_pos (by decide))) price hp n
  simpa only [Diagnostics.fullPool,Diagnostics.charge, Bool.false_eq_true, ↓reduceIte,
    Diagnostics.indices,List.length_ofFn] using h


/-! ## Read-first normal form for uninformative rejection

A local validator is blind if every incorrect proposal admits a common
diagnostic. Other diagnostics may exist. Worst-case strategies must still
handle the common one. This covers ordinary location-only feedback.
-/

def Blind (c : Site) := ∃ d, ∀ x q, x ≠ q → c.error x q d

/-- Read adaptively until it is affordable to enumerate all survivors.
There are no more reads once the enumeration starts. -/
inductive Frontload (c : Site) (s : Nat) : Range c → Nat → Prop where
  | read {X n} (r : c.Read) : c.price r ≤ n →
      (∀ d, live (readSet X r d) → Frontload c s (readSet X r d) (n - c.price r)) →
      Frontload c s X n
  | list {X n} (xs : List c.Value) : (∀ x, X x → x ∈ xs) →
      s * (xs.length - 1) ≤ n → Frontload c s X n

/-- A precomputed list needs at most one charged failure per item except
the last. This holds even for highly informative validators. -/
theorem enumerate (yes : live X) (xs : List c.Value)
    (covers : ∀ x, X x → x ∈ xs) (cost : s * (xs.length - 1) ≤ n) :
    Local c s X n := by
  induction xs generalizing X n with
  | nil =>
    obtain ⟨x,hx⟩ := yes
    have := covers x hx
    simp at this
  | cons q xs ih =>
    have tail : ∀ d x, badSet X q d x → x ∈ xs := fun d x h =>
      (List.mem_cons.mp (covers x h.1)).resolve_left ((c.honest x q).mp ⟨d,h.2⟩)
    simp only [List.length_cons,Nat.add_sub_cancel] at cost
    have step : ∀ d, live (badSet X q d) → s * (xs.length - 1) + s ≤ n := by
      rintro d ⟨x,hx⟩
      have pos := List.length_pos_of_mem (tail d x hx)
      have eq : s * (xs.length - 1 + 1) = s * xs.length := congrArg (s * ·) (show xs.length - 1 + 1 = xs.length by omega)
      rw [Nat.mul_add,Nat.mul_one] at eq
      omega
    refine .submit q ?_ ?_
    · intro d h
      have := step d h
      omega
    · intro d h
      have := step d h
      exact ih h (tail d) (by omega)

theorem Frontload.policy (ready : Frontload c s X n) (yes : live X) : Local c s X n := by
  induction ready with
  | read r cost _ ih => exact .read r cost fun d h => ih d h h
  | list xs covers cost => exact enumerate yes xs covers cost

/-- Extending a read-first tree by a single possible target costs at most
one extra failure. A previously impossible branch can output that target. -/
theorem Frontload.extend (p : Frontload c s X n) (q : c.Value)
    {Y : Range c} (extra : ∀ x, Y x → x = q ∨ X x) (larger : s + n ≤ m) :
    Frontload c s Y m := by
  induction p generalizing Y m with
  | @read X n r cost _ ih =>
    refine .read r (by omega) ?_
    intro d _
    by_cases yes : live (readSet X r d)
    · refine ih d yes ?_ (by omega)
      intro x hx
      rcases extra x hx.1 with eq | old
      · exact Or.inl eq
      · exact Or.inr ⟨old,hx.2⟩
    · refine .list [q] ?_ (by simp)
      intro x hx
      rcases extra x hx.1 with eq | old
      · simp [eq]
      · exact False.elim (yes ⟨x,old,hx.2⟩)
  | list xs covers cost =>
    refine .list (q :: xs) ?_ ?_
    · intro x hx
      exact List.mem_cons.mpr ((extra x hx).imp_right (covers x))
    · simp only [List.length_cons,Nat.add_sub_cancel]
      have h := Nat.mul_le_mul_left s (show xs.length ≤ xs.length-1+1 by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega

theorem frontload (h : Blind c) (p : Local c s X n) : Frontload c s X n := by
  obtain ⟨d,common⟩ := h
  induction p with
  | read r cost _ ih => exact .read r cost ih
  | @submit X n q cost _ ih =>
    by_cases yes : live (badSet X q d)
    · have := cost d yes
      refine (ih d yes).extend q ?_ (by omega)
      intro x hx
      exact Classical.or_iff_not_imp_left.mpr (fun ne => ⟨hx,common x q ne⟩)
    · refine .list [q] ?_ (by simp)
      intro x hx
      have eq : x = q := Classical.byContradiction (fun ne => yes ⟨x,hx,common x q ne⟩)
      simp [eq]

theorem read_first (h : Blind c) (yes : live X) :
    Local c s X n ↔ Frontload c s X n :=
  ⟨frontload h,fun p => p.policy yes⟩


theorem distinct_le {A : Type} {xs ys : List A} (nd : xs.Nodup)
    (subset : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have mem := subset x (.head _)
    have pos := List.length_pos_of_mem mem
    have step : xs.length ≤ (ys.erase x).length := by
      apply ih nd
      intro y hy
      exact (List.mem_erase_of_ne (by rintro rfl; contradiction)).mpr (subset y (.tail _ hy))
    rw [List.length_erase_of_mem mem] at step
    rw [List.length_cons]
    omega

/-- A class of values that every read can leave unresolved gives a lower
bound on the number of failures regardless of how the reads are chosen. -/
theorem inseparable (p : Frontload c s X n) (xs : List c.Value) (nd : xs.Nodup)
    (inside : ∀ x, x ∈ xs → X x)
    (same : ∀ r, ∃ a, ∀ x, x ∈ xs → c.sees x r a) :
    s * (xs.length - 1) ≤ n := by
  induction p with
  | @read X n r cost _ ih =>
    obtain ⟨a,ha⟩ := same r
    by_cases ne : xs = []
    · simp [ne]
    · have inc : ∀ x, x ∈ xs → readSet X r a x := fun x hx => ⟨inside x hx,ha x hx⟩
      have : live (readSet X r a) := ⟨xs.head ne,inc _ (List.head_mem ne)⟩
      exact Nat.le_trans (ih a this inc) (Nat.sub_le _ _)
  | list ys covers cost =>
    have h := distinct_le nd (fun x hx => covers x (inside x hx))
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)) cost

/-- A single coarse signature is available at a fixed price R. The editor
may repeat it as often as it wishes. -/
def partitionSite {A D : Type} (f : A → D) (R : Nat) (hp : 0 < R) : Site where
  Value := A
  Msg := Unit
  Read := Unit
  Answer := D
  price := fun _ => R
  paid := fun _ => hp
  sees x _ d := f x = d
  available := fun x _ => ⟨f x,rfl⟩
  error x q _ := x ≠ q
  honest := by simp

variable {A D : Type} [DecidableEq D]

def fiber (f : A → D) (xs : List A) (d : D) : List A :=
  xs.filter (fun x => decide (f x = d))

theorem in_fiber (f : A → D) (xs : List A) (d : D) (x : A) :
    x ∈ fiber f xs d ↔ x ∈ xs ∧ f x = d := by simp [fiber]

/-- The worst surviving class has k elements. A read may reduce q
candidates to k even though it identifies no single candidate uniquely. -/
theorem partition_opt (f : A → D) (hp : 0 < R) (xs : List A) (nd : xs.Nodup)
    (ne : xs ≠ []) (s k : Nat) (cap : ∀ d, (fiber f xs d).length ≤ k)
    (attain : ∃ d, (fiber f xs d).length = k) :
    Opt (c := partitionSite f R hp) s (fun x => x ∈ xs)
      (min (s * (xs.length - 1)) (R + s * (k-1))) := by
  have yes : live (c := partitionSite f R hp) (fun x => x ∈ xs) :=
    ⟨xs.head ne,List.head_mem ne⟩
  constructor
  · by_cases le : s * (xs.length - 1) ≤ R + s * (k-1)
    · rw [Nat.min_eq_left le]
      exact enumerate yes xs (fun _ h => h) (Nat.le_refl _)
    · rw [Nat.min_eq_right (by omega)]
      refine .read () (Nat.le_add_right _ _) ?_
      intro d hd
      refine enumerate hd (fiber f xs d) ?_ ?_
      · exact fun x h => (in_fiber f xs d x).mpr h
      · change s * ((fiber f xs d).length - 1) ≤ R + s * (k-1) - R
        have := Nat.mul_le_mul_left s (Nat.sub_le_sub_right (cap d) 1)
        omega
  · intro n p
    have blind : Blind (partitionSite f R hp) := ⟨(),fun _ _ ne => ne⟩
    cases frontload blind p with
    | list ys subset cost =>
      have h := distinct_le nd subset
      have := Nat.mul_le_mul_left s (Nat.sub_le_sub_right h 1)
      omega
    | read r cost ih =>
      obtain ⟨d,eq⟩ := attain
      have pos : 0 < k := by
        let x := xs.head ne
        have mem : x ∈ fiber f xs (f x) := (in_fiber _ _ _ _).mpr ⟨List.head_mem _,rfl⟩
        exact Nat.lt_of_lt_of_le (List.length_pos_of_mem mem) (cap _)
      have dne : fiber f xs d ≠ [] := by intro bad; simp [bad] at eq; omega
      have hmem : ∀ x, x ∈ fiber f xs d →
          readSet (c := partitionSite f R hp) (fun y => y ∈ xs) r d x :=
        fun x h => (in_fiber f xs d x).mp h
      have rec := ih d ⟨_,hmem _ (List.head_mem dne)⟩
      have h := inseparable rec (fiber f xs d) (nd.sublist List.filter_sublist) hmem
        (fun _ => ⟨d,fun x hx => ((in_fiber _ _ _ _).mp hx).2⟩)
      rw [eq] at h
      change R ≤ n at cost
      change s * (k-1) ≤ n - R at h
      omega

end Hybrid
