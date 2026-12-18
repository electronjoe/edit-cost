import Std

/-!
# What can four aggregate success rates identify?
For each task and fixed randomness assume four potential 0/1 results
B (baseline), L (location), T (tests), C (combination). Given only
the four success counts, bound J, the number passing C but failing both
single signals. Q counts baseline successes lost by at least one single.
All integer bounds are sharp over 16-cell joint tables. No agent monotonicity
or particular coupling across trials is assumed in the main theorem.

An illustrative use with reported percentages at one decimal place is
included. Those are hypothetical common populations scaled to 1000. They
are not issue-level data or sampling intervals.
-/
namespace ArmBounds

/-- Within a stratum of (L,T), the four joint (B,C) counts. -/
structure Cell where
  neither : Nat
  base : Nat
  combo : Nat
  both : Nat

def Cell.n (x : Cell) := x.neither + x.base + x.combo + x.both
def Cell.b (x : Cell) := x.base + x.both
def Cell.c (x : Cell) := x.combo + x.both

/-- The stratum labels here are the observed single-arm success bits. -/
structure Table where
  none : Cell
  left : Cell
  right : Cell
  both : Cell

def Fits (x : Table) (n b l t c : Nat) : Prop :=
  x.none.n + x.left.n + x.right.n + x.both.n = n ∧
  x.none.b + x.left.b + x.right.b + x.both.b = b ∧
  x.left.n + x.both.n = l ∧
  x.right.n + x.both.n = t ∧
  x.none.c + x.left.c + x.right.c + x.both.c = c

def Joint (x : Table) := x.none.c
def Lost (x : Table) := x.none.b + x.left.b + x.right.b
def Shared (x : Table) := x.both.n - x.both.b
def Drop (x : Table) := x.left.n + x.right.n + x.both.n -
  (x.left.c + x.right.c + x.both.c)
def Monotone (x : Table) := Lost x = 0 ∧ Drop x = 0

variable {n b l t c q j i : Nat}

theorem capacity (x : Cell) : x.b ≤ x.n ∧ x.c ≤ x.n := by
  unfold Cell.n Cell.b Cell.c
  omega

theorem realize (hb : b ≤ n) (hc : c ≤ n) :
    ∃ x : Cell, x.n = n ∧ x.b = b ∧ x.c = c := by
  refine ⟨⟨n - max b c, b - c, c - b, min b c⟩, ?_⟩
  simp only [Cell.n, Cell.b, Cell.c]
  omega

theorem decompose {x : Table} (h : Fits x n b l t c) :
    c + b + Shared x + Drop x = l + t + Joint x + Lost x := by
  have := capacity x.both
  have hl := capacity x.left
  have hr := capacity x.right
  unfold Fits at h
  unfold Joint Lost Shared Drop
  omega

theorem distribute {a b c w : Nat} (h : w ≤ a+b+c) :
    ∃ x y z : Nat, x ≤ a ∧ y ≤ b ∧ z ≤ c ∧ x+y+z = w := by
  refine ⟨min w a, min (w-a) b, w-(a+b), ?_⟩
  omega

/-- Construct a joint law with i successes shared by L and T.
Baseline successes are packed into that intersection first. -/
theorem witness (hb : b ≤ n) (il : i ≤ l) (it : i ≤ t)
    (hs : j + l + t ≤ n + i) (hc : j ≤ c) (hu : c + i ≤ j + l + t) :
    ∃ x : Table, Fits x n b l t c ∧ Joint x = j ∧ Lost x = b - i ∧
      Drop x = j + l + t - (c + i) := by
  let d := l - i
  let e := t - i
  let k := n + i - (l+t)
  let w := c - j
  have nn : k + d + e + i = n := by unfold k d e; omega
  obtain ⟨zb,xb,yb,zbl,xbl,ybl,bl⟩ := distribute (a := k) (b := d) (c := e)
    (w := b-i) (by omega)
  obtain ⟨xc,yc,vc,xcl,ycl,vcl,cl⟩ := distribute (a := d) (b := e) (c := i)
    (w := w) (by unfold w; omega)
  obtain ⟨z,zn,zB,zC⟩ := realize zbl (c := j) (by omega)
  obtain ⟨x,xn,xB,xC⟩ := realize xbl xcl
  obtain ⟨y,yn,yB,yC⟩ := realize ybl ycl
  obtain ⟨v,vn,vB,vC⟩ := realize (b := min b i) (by omega) vcl
  refine ⟨⟨z,x,y,v⟩, ?_⟩
  simp only [Fits, Joint, Lost, Drop, zn, zB, zC, xn, xB, xC, yn, yB, yC, vn, vB, vC]
  have d1 : d + i = l := by unfold d; omega
  have e1 : e + i = t := by unfold e; omega
  have w1 : w + j = c := by unfold w; omega
  refine ⟨⟨nn, ?_, d1, e1, ?_⟩, True.intro, bl, ?_⟩
  · rw [bl]
    exact Nat.sub_add_min_cancel b i
  · rw [Nat.add_assoc j, Nat.add_assoc j, cl, Nat.add_comm]
    exact w1
  · rw [cl]
    unfold w d e
    omega

/-- Exact identified set with a cap q on the number of baseline successes
that at least one single-arm treatment loses. -/
theorem sharp (hb : b ≤ n) (hc : c ≤ n)
    (bl : b ≤ l+q) (bt : b ≤ t+q) :
    (∃ x : Table, Fits x n b l t c ∧ Joint x = j ∧ Lost x ≤ q) ↔
    c + (b - q) ≤ l + t + j ∧ j ≤ c ∧ j + max l t ≤ n := by
  constructor
  · rintro ⟨x,h,hj,hq⟩
    have := decompose h
    have hz := capacity x.none
    have hx := capacity x.left
    have hy := capacity x.right
    have hv := capacity x.both
    unfold Fits at h
    unfold Joint at *
    omega
  · rintro ⟨h1,h2,h3⟩
    let a := max (b-q) (j+l+t-n)
    obtain ⟨x,hx,hj,hq,_⟩ := witness (i := a) (l:=l) (t:=t) hb (by unfold a; omega)
      (by unfold a; omega) (by unfold a; omega) h2 (by unfold a; omega)
    exact ⟨x,hx,hj,by unfold a at hq; omega⟩

theorem unrestricted (hb : b ≤ n) (hc : c ≤ n) :
    (∃ x : Table, Fits x n b l t c ∧ Joint x = j) ↔
    c ≤ l + t + j ∧ j ≤ c ∧ j + max l t ≤ n := by
  have r := sharp (l:=l) (t:=t) (j:=j) (q:=n) hb hc (by omega) (by omega)
  have u : b - n = 0 := by omega
  rw [u, Nat.add_zero] at r
  constructor
  · rintro ⟨x,h,hj⟩
    apply r.mp
    refine ⟨x,h,hj,?_⟩
    unfold Fits at h
    unfold Lost
    omega
  · intro w
    obtain ⟨x,h,hj,_⟩ := r.mpr w
    exact ⟨x,h,hj⟩

theorem monotone_range (bl : b ≤ l) (_bt : b ≤ t)
    (lc : l ≤ c) (_tc : t ≤ c) (cn : c ≤ n) :
    (∃ x : Table, Fits x n b l t c ∧ Joint x = j ∧ Monotone x) ↔
    c + b ≤ l + t + j ∧ j + max l t ≤ c := by
  constructor
  · rintro ⟨x,h,hj,hq,hd⟩
    have he := decompose h
    have hv := capacity x.both
    unfold Fits at h
    have hl := capacity x.left
    have hr := capacity x.right
    unfold Lost at he hq
    unfold Shared at he
    unfold Drop at hd
    unfold Joint at he hj
    rcases Nat.le_total l t with hlt|htl
    · rw [Nat.max_eq_right hlt]; omega
    · rw [Nat.max_eq_left htl]; omega
  · rintro ⟨h1,h2⟩
    let a := j+l+t-c
    obtain ⟨x,hx,hj,hq,hd⟩ := witness (b:=b) (n:=n) (l:=l) (t:=t)
      (j:=j) (c:=c) (i:=a) (by omega) (by unfold a; omega) (by unfold a; omega)
      (by unfold a; omega) (by omega) (by unfold a; omega)
    refine ⟨x,hx,hj,?_⟩
    unfold Monotone
    unfold a at hq hd
    omega

theorem pro_illustration (j : Nat) :
    (∃ x : Table, Fits x 1000 200 260 540 800 ∧ Joint x = j) ↔ j ≤ 460 := by
  rw [unrestricted (by decide) (by decide)]
  omega

theorem pro_monotone (j : Nat) :
    (∃ x : Table, Fits x 1000 200 260 540 800 ∧ Joint x = j ∧ Monotone x) ↔
    200 ≤ j ∧ j ≤ 260 := by
  rw [monotone_range (by decide) (by decide) (by decide) (by decide) (by decide)]
  omega

theorem verified_illustration (j : Nat) :
    (∃ x : Table, Fits x 1000 230 400 560 649 ∧ Joint x = j) ↔ j ≤ 440 := by
  rw [unrestricted (by decide) (by decide)]
  omega

theorem verified_monotone (j : Nat) :
    (∃ x : Table, Fits x 1000 230 400 560 649 ∧ Joint x = j ∧ Monotone x) ↔
    j ≤ 89 := by
  rw [monotone_range (by decide) (by decide) (by decide) (by decide) (by decide)]
  omega

end ArmBounds
