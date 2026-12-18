import EditCost.Architecture.Hierarchy

/-!
# Read routes through an arbitrary validation tree

A disclosing read may span leaves from different jobs and overlap any earlier
or later read. Failures can be reported in any nested combination of serial
(first error or an adversarial error) and simultaneous jobs. All schedules
may react to observations at every step, including after a failure.

The additional certificate needed here is uniform resistance: from any
positive-rank state, for any proposed patch, some legitimate failure response
decreases the remaining rank by at most one *for every future disclosure
mask at once*. Ordinary one-shot resistance for the current largest job
would not suffice if that job were later fully read. The leaf, serial and
batch constructors below prove this stronger invariant compositionally.

For a complete disclosure path, zero the ranks of the revealed leaves,
add at serial nodes, take maxima at batch nodes, and add one success at
the top. Multiply this by the submission price and add the path bill.
The minimum over legal paths is exact even for adaptive interleaving.
-/

namespace BundleTree

open Hierarchy (Node)
open Diagnostics (Channel Pool diagnostic charge)

structure Tree where
  node : Node
  Mask : Type
  Obs : Type
  nil : Mask
  join : Mask → Mask → Mask
  see : Mask → node.c.Value → Obs
  narrow : node.c.State → Mask → Obs → node.c.State
  remain : node.c.State → Mask → Nat
  start : ∀ b, remain b nil = node.c.rank b
  step : ∀ b m o t, remain (narrow b m o) t = remain b (join m t)
  keep : ∀ b m x, node.c.possible b x → node.c.possible (narrow b m (see m x)) x
  fiber : ∀ b m x y, node.c.possible b y → node.c.possible (narrow b m (see m y)) x →
    node.c.possible b x ∧ see m x = see m y
  resist : ∀ b q, 0 < node.c.rank b → ∃ d u, (∀ t, remain b t ≤ remain u t + 1) ∧
    ∀ x, node.c.possible u x → node.c.possible b x ∧ node.c.reply x q d

/-- An arbitrary ranked local validator with a known-state representation. -/
def leaf (c : Node) : Tree where
  node := c
  Mask := Bool
  Obs := Option c.c.Value
  nil := false
  join := fun i j => i || j
  see := fun m x => if m then some x else none
  narrow := fun b m o => if m then c.known (o.getD (c.c.pick b)) else b
  remain := fun b m => if m then 0 else c.c.rank b
  start := by intro b; rfl
  step := by intro b m o t; cases m <;> simp [c.zero]
  keep := by intro b m x hx; cases m <;> simp [hx,c.exact_value]
  fiber := by
    intro b m x y hy hx
    cases m
    · exact ⟨hx,rfl⟩
    · have eq : x = y := (c.exact_value y x).mp hx
      subst x; exact ⟨hy,rfl⟩
  resist := by
    intro b q h
    obtain ⟨d,u,hu,keep⟩ := c.c.resist b q h
    exact ⟨d,u,fun t => by cases t <;> simp [hu],keep⟩

theorem zero_fixed (c : Channel) (b : c.State) (hz : ¬0 < c.rank b)
    (x : c.Value) (hx : c.possible b x) : x = c.pick b := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨d, hd⟩ := (c.truthful x _).mpr ne
  have := (c.progress b x d hx hd).2
  omega

/-- In serial mode, a left reply gives no evidence about the right child.
If the left rank is zero, its value is fixed. Even fixed-priority reporting
can then use the right reply, unless the left proposal was already wrong. -/
def serial (ordered : Bool) (a b : Tree) : Tree where
  node := Hierarchy.serial ordered a.node b.node
  Mask := a.Mask × b.Mask
  Obs := a.Obs × b.Obs
  nil := (a.nil,b.nil)
  join := fun m t => (a.join m.1 t.1, b.join m.2 t.2)
  see := fun m x => (a.see m.1 x.1,b.see m.2 x.2)
  narrow := fun u m o => (a.narrow u.1 m.1 o.1,b.narrow u.2 m.2 o.2)
  remain := fun u m => a.remain u.1 m.1 + b.remain u.2 m.2
  start := by intro u; rw [a.start,b.start]; rfl
  step := by intro u m o t; rw [a.step,b.step]
  keep := by
    rintro ⟨u,v⟩ ⟨m,t⟩ ⟨x,y⟩ ⟨hx,hy⟩
    exact ⟨a.keep u m x hx,b.keep v t y hy⟩
  fiber := by
    rintro ⟨u,v⟩ ⟨m,t⟩ ⟨x,y⟩ ⟨p,q⟩ ⟨hp,hq⟩ ⟨hx,hy⟩
    obtain ⟨h,e⟩ := a.fiber u m x p hp hx
    obtain ⟨j,f⟩ := b.fiber v t y q hq hy
    exact ⟨⟨h,j⟩,Prod.ext e f⟩
  resist := by
    rintro ⟨u,v⟩ ⟨p,q⟩ pos
    change 0 < a.node.c.rank u + b.node.c.rank v at pos
    by_cases h : 0 < a.node.c.rank u
    · obtain ⟨d,w,hw,keep⟩ := a.resist u p h
      refine ⟨.inl d,(w,v),?_,?_⟩
      · rintro ⟨m,t⟩
        change a.remain u m + b.remain v t ≤ a.remain w m + b.remain v t + 1
        have := hw m
        omega
      · rintro ⟨x,y⟩ ⟨hx,hy⟩
        obtain ⟨old,msg⟩ := keep x hx
        exact ⟨⟨old,hy⟩,msg⟩
    · by_cases e : a.node.c.pick u = p
      · obtain ⟨d,w,hw,keep⟩ := b.resist v q (by omega)
        refine ⟨.inr d,(u,w),?_,?_⟩
        · rintro ⟨m,t⟩
          exact Nat.le_trans (Nat.add_le_add_left (hw t) (a.remain u m))
            (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
        · rintro ⟨x,y⟩ ⟨hx,hy⟩
          obtain ⟨old,msg⟩ := keep y hy
          exact ⟨⟨hx,old⟩,fun _ => (zero_fixed a.node.c u h x hx).trans e,msg⟩
      · obtain ⟨d,hd⟩ := (a.node.c.truthful _ _).mpr e
        refine ⟨.inl d,(u,v),fun _ => Nat.le_succ _,?_⟩
        rintro ⟨x,y⟩ ⟨hx,hy⟩
        refine ⟨⟨hx,hy⟩,?_⟩
        change a.node.c.reply x p d
        rw [zero_fixed a.node.c u h x hx]
        exact hd

theorem resist_or_silent (a : Tree) (b : a.node.c.State) (q : a.node.c.Value) :
    ∃ (d : Option a.node.c.Message) (u : a.node.c.State), (∀ m, a.remain b m ≤ a.remain u m + 1) ∧
      (0 < a.node.c.rank b → d ≠ none) ∧
      ∀ x, a.node.c.possible u x → a.node.c.possible b x ∧ Parallel.says a.node.c x q d := by
  by_cases pos : 0 < a.node.c.rank b
  · obtain ⟨d,u,hu,keep⟩ := a.resist b q pos
    exact ⟨some d,u,hu,by simp,keep⟩
  · obtain ⟨d,hd⟩ := Hierarchy.local_report a.node.c (a.node.c.pick b) q
    refine ⟨d,b,fun _ => Nat.le_succ _,fun h => False.elim (pos h),?_⟩
    intro x hx
    exact ⟨hx, by rw [zero_fixed a.node.c b pos x hx]; exact hd⟩

theorem mismatch (c : Channel) (x q : c.Value) (d : Option c.Message)
    (h : Parallel.says c x q d) (ne : d ≠ none) : x ≠ q := by
  cases d with
  | none => contradiction
  | some d => exact (c.truthful _ _).mp ⟨d,h⟩

/-- Simultaneous replies. Resist independently on *both* children, not just
one currently largest child, because subsequent reads may favor either. -/
def batch (a b : Tree) : Tree where
  node := Hierarchy.batch a.node b.node
  Mask := a.Mask × b.Mask
  Obs := a.Obs × b.Obs
  nil := (a.nil,b.nil)
  join := fun m t => (a.join m.1 t.1, b.join m.2 t.2)
  see := fun m x => (a.see m.1 x.1,b.see m.2 x.2)
  narrow := fun u m o => (a.narrow u.1 m.1 o.1,b.narrow u.2 m.2 o.2)
  remain := fun u m => max (a.remain u.1 m.1) (b.remain u.2 m.2)
  start := by intro u; rw [a.start,b.start]; rfl
  step := by intro u m o t; rw [a.step,b.step]
  keep := by
    rintro ⟨u,v⟩ ⟨m,t⟩ ⟨x,y⟩ ⟨hx,hy⟩
    exact ⟨a.keep u m x hx,b.keep v t y hy⟩
  fiber := by
    rintro ⟨u,v⟩ ⟨m,t⟩ ⟨x,y⟩ ⟨p,q⟩ ⟨hp,hq⟩ ⟨hx,hy⟩
    obtain ⟨h,e⟩ := a.fiber u m x p hp hx
    obtain ⟨j,f⟩ := b.fiber v t y q hq hy
    exact ⟨⟨h,j⟩,Prod.ext e f⟩
  resist := by
    rintro ⟨u,v⟩ ⟨p,q⟩ pos
    change 0 < max (a.node.c.rank u) (b.node.c.rank v) at pos
    obtain ⟨d,c,hc,wrong1,keep1⟩ := resist_or_silent a u p
    obtain ⟨e,f,hf,wrong2,keep2⟩ := resist_or_silent b v q
    refine ⟨(d,e),(c,f),?_,?_⟩
    · rintro ⟨m,t⟩
      change max (a.remain u m) (b.remain v t) ≤ max (a.remain c m) (b.remain f t) + 1
      have := hc m
      have := hf t
      omega
    · rintro ⟨x,y⟩ ⟨hx,hy⟩
      obtain ⟨oldx,mx⟩ := keep1 x hx
      obtain ⟨oldy,my⟩ := keep2 y hy
      refine ⟨⟨oldx,oldy⟩,?_,mx,my⟩
      intro eq
      by_cases h : 0 < a.node.c.rank u
      · exact mismatch a.node.c x p d mx (wrong1 h) (congrArg Prod.fst eq)
      · exact mismatch b.node.c y q e my (wrong2 (by omega)) (congrArg Prod.snd eq)

structure Network (t : Tree) (L Q : Type) where
  allowed : L → Q → Prop
  move : L → Q → L
  price : L → Q → Nat
  scope : L → Q → t.Mask

inductive Plan (t : Tree) (Q : Type) where
  | stop
  | read (q : Q) (next : t.Obs → Plan t Q)
  | submit (q : t.node.c.Value) (next : t.node.c.Message → Plan t Q)

variable {t : Tree} {L Q : Type} (a : Network t L Q) (s : Nat)

def wins : Plan t Q → L → Nat → t.node.c.Value → Prop
  | .stop, _, _, _ => False
  | .read q next, l, n, x =>
      a.allowed l q ∧ a.price l q ≤ n ∧
      wins (next (t.see (a.scope l q) x)) (a.move l q) (n - a.price l q) x
  | .submit q next, l, n, x =>
      s ≤ n ∧ ∀ d, t.node.c.reply x q d → wins (next d) l (n-s) x

def feasible (b : t.node.c.State) (l : L) (n : Nat) : Prop :=
  ∃ plan : Plan t Q, ∀ x, t.node.c.possible b x → wins a s plan l n x

def legal : L → List Q → Prop
  | _, [] => True
  | l, q::rest => a.allowed l q ∧ legal (a.move l q) rest

def bill : L → List Q → Nat
  | _, [] => 0
  | l, q::rest => a.price l q + bill (a.move l q) rest

def seen : L → List Q → t.Mask
  | _, [] => t.nil
  | l, q::rest => t.join (a.scope l q) (seen (a.move l q) rest)

def price (b : t.node.c.State) (l : L) (path : List Q) :=
  bill a l path + s * (1 + t.remain b (seen a l path))

theorem empty_price (b : t.node.c.State) (l : L) :
    price a s b l [] = s * (1 + t.node.c.rank b) := by
  simp [price,seen,bill,t.start]

theorem read_price (b : t.node.c.State) (l : L) (q : Q) (path : List Q) (o : t.Obs) :
    price a s b l (q::path) =
    a.price l q + price a s (t.narrow b (a.scope l q) o) (a.move l q) path := by
  simp [price,bill,seen,t.step,Nat.add_assoc]

theorem lower (plan : Plan t Q) (b : t.node.c.State) (l : L) (n : Nat)
    (h : ∀ x, t.node.c.possible b x → wins a s plan l n x) :
    ∃ path, legal a l path ∧ price a s b l path ≤ n := by
  induction plan generalizing b l n with
  | stop => exact False.elim (h _ (t.node.c.live b))
  | read q next ih =>
    let ans := t.see (a.scope l q) (t.node.c.pick b)
    let u := t.narrow b (a.scope l q) ans
    have h0 := h _ (t.node.c.live b)
    rw [wins] at h0
    have sub : ∀ x, t.node.c.possible u x →
        wins a s (next ans) (a.move l q) (n - a.price l q) x := by
      intro x hx
      obtain ⟨prior,same⟩ := t.fiber b (a.scope l q) x _ (t.node.c.live b) hx
      have this := h x prior
      rw [wins,same] at this
      exact this.2.2
    obtain ⟨path,hl,hp⟩ := ih ans u (a.move l q) (n - a.price l q) sub
    refine ⟨q::path,⟨h0.1,hl⟩,?_⟩
    rw [read_price a s _ _ _ _ ans]
    change a.price l q + price a s u (a.move l q) path ≤ n
    omega
  | submit patch next ih =>
    have h0 := h _ (t.node.c.live b)
    rw [wins] at h0
    by_cases pos : 0 < t.node.c.rank b
    · obtain ⟨d,u,hu,keep⟩ := t.resist b patch pos
      have sub : ∀ x, t.node.c.possible u x → wins a s (next d) l (n-s) x := by
        intro x hx
        obtain ⟨old,msg⟩ := keep x hx
        have this := h x old
        rw [wins] at this
        exact this.2 d msg
      obtain ⟨path,hl,hp⟩ := ih d u l (n-s) sub
      refine ⟨path,hl,?_⟩
      have step := hu (seen a l path)
      have bound := Nat.mul_le_mul_left s (Nat.add_le_add_left step 1)
      rw [Nat.add_comm (t.remain u _), Nat.mul_add s 1 (1 + _),Nat.mul_one] at bound
      unfold price at *
      omega
    · refine ⟨[], trivial, ?_⟩
      rw [empty_price, Nat.eq_zero_of_not_pos pos, Nat.add_zero, Nat.mul_one]
      exact h0.1

def retry (b : t.node.c.State) : Nat → Plan t Q
  | 0 => .stop
  | k+1 => .submit (t.node.c.pick b) fun d => retry (t.node.c.after b d) k

theorem retry_wins (l : L) (x : t.node.c.Value) (b : t.node.c.State)
    (hx : t.node.c.possible b x) (k n : Nat)
    (cost : s*k ≤ n) (rank : t.node.c.rank b < k) : wins a s (retry b k) l n x := by
  induction k generalizing n b with
  | zero => omega
  | succ k ih =>
    rw [Nat.mul_succ] at cost
    rw [retry,wins]
    refine ⟨by omega,?_⟩
    intro d msg
    obtain ⟨keep,drop⟩ := t.node.c.progress b x d hx msg
    exact ih _ keep (n-s) (by omega) (by omega)

/-- An explicit strategy along the fixed route, with no further reads once
the first proposal has been made. -/
def execute (b : t.node.c.State) (l : L) : List Q → Plan t Q
  | [] => retry b (1+t.node.c.rank b)
  | q::path => .read q fun o =>
      execute (t.narrow b (a.scope l q) o) (a.move l q) path

theorem upper (b : t.node.c.State) (l : L) (path : List Q) (n : Nat)
    (hl : legal a l path) (hp : price a s b l path ≤ n) :
    ∀ x, t.node.c.possible b x → wins a s (execute a b l path) l n x := by
  induction path generalizing l b n with
  | nil =>
    rw [empty_price] at hp
    intro x hx
    rw [execute]
    exact retry_wins a s l x b hx _ _ hp (by omega)
  | cons q path ih =>
    intro x hx
    rw [legal] at hl
    rw [read_price a s _ _ _ _ (t.see (a.scope l q) x)] at hp
    rw [execute,wins]
    refine ⟨hl.1,by omega,?_⟩
    exact ih _ _ _ hl.2 (by omega) x (t.keep _ _ x hx)

/-- Exact cost characterization for arbitrary nesting, legal read paths,
unequal read prices, and disclosure of overlapping subsets of leaves. -/
theorem optimum (b : t.node.c.State) (l : L) (n : Nat) :
    feasible a s b l n ↔
      ∃ path, legal a l path ∧ price a s b l path ≤ n := by
  constructor
  · rintro ⟨plan,h⟩
    exact lower a s plan b l n h
  · rintro ⟨path,hl,hp⟩
    exact ⟨execute a b l path, upper a s b l path n hl hp⟩

theorem serial_rank (ordered : Bool) (u v : Tree)
    (b : u.node.c.State) (c : v.node.c.State) (m : u.Mask) (r : v.Mask) :
    (serial ordered u v).remain (b,c) (m,r) = u.remain b m + v.remain c r := rfl

theorem batch_rank (u v : Tree) (b : u.node.c.State) (c : v.node.c.State)
    (m : u.Mask) (r : v.Mask) :
    (batch u v).remain (b,c) (m,r) = max (u.remain b m) (v.remain c r) := rfl

theorem leaf_rank {A : Type} [DecidableEq A] (correct : Bool) (b : Pool A) (m : Bool) :
    (leaf (Hierarchy.leaf A correct)).remain b m =
      if m then 0 else charge correct b.values.length := rfl

/-!
## Concrete counterexample to buying only documents with positive one-step gain

Two parallel jobs each report their first wrong value among two 16-way
choices. One read resolves the entire left job, or the entire right job.
At positive price either read on its own increases total cost. Together
the reads can be optimal. All printed numbers include the final success.
-/

def slot := leaf (Hierarchy.leaf (Fin 16) false)
def job := serial true slot slot
def twins := batch job job
def initial : twins.node.c.State :=
  let z := Diagnostics.fullPool 16 (by decide)
  ((z,z),(z,z))

def documents (p : Nat) : Network twins Unit Bool where
  allowed _ _ := True
  move _ _ := ()
  price _ _ := p
  scope _ q := ((q,q),(!q,!q))

theorem no_document (p : Nat) : price (documents p) 1 initial () [] = 31 := by
  rfl

theorem one_document (p : Nat) (x : Bool) :
    price (documents p) 1 initial () [x] = p + 31 := by
  cases x <;> rfl

theorem both_documents (p : Nat) :
    price (documents p) 1 initial () [true,false] = p + p + 1 := by
  rfl

theorem complementary (p n : Nat) :
    feasible (documents p) 1 initial () n ↔ 31 ≤ n ∨ p + p + 1 ≤ n := by
  rw [optimum]
  constructor
  · rintro ⟨path,_,hp⟩
    match path with
    | [] => exact .inl (by rwa [no_document] at hp)
    | [x] => rw [one_document] at hp; omega
    | x::y::rest =>
      unfold price at hp
      rw [bill,bill,Nat.one_mul] at hp
      change p + (p + _) + _ ≤ n at hp
      omega
  · rintro (h|h)
    · exact ⟨[], trivial, by rwa [no_document]⟩
    · exact ⟨[true,false],⟨trivial,trivial,trivial⟩,by rwa [both_documents]⟩

end BundleTree
