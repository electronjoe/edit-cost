import EditCost.Accessibility.BundleTree

/-!
# Checkable lower bound for read decisions

Allocate nonnegative integer weights to leaves. The scale D*s can represent
fractional weights in units of 1/D for submission fee s. At a serial fork
both children receive the full local scale, while at a batch fork their
scales must sum to the parent's scale. At each leaf the allocated weight
is at most its scale times its initial rank. A document's load is the sum
of weights of all leaves it discloses, with full charge even for overlap.

If load is bounded by D times each read's price, the editor must pay at
least one submission plus total weight divided by D. A nonnegative credit
function on cursor states can also transfer slack from prerequisite reads
to later discounts. All certificates are sufficient bounds. Their existence
at the adaptive optimum is not assumed.
-/

namespace BundlePrices

open BundleTree (Tree Network feasible legal seen price bill serial batch leaf)
open Hierarchy (Node)

structure Allocation (t : Tree) (b : t.node.c.State) (k : Nat) where
  rest : t.Mask → Nat
  load : t.Mask → Nat
  cap : ∀ m, rest m ≤ k * t.remain b m
  cover : ∀ m u, rest u ≤ load m + rest (t.join m u)

def single (c : Node) (b : c.c.State) (k w : Nat) (h : w ≤ k * c.c.rank b) :
    Allocation (leaf c) b k where
  rest := fun m => if @id Bool m = true then 0 else w
  load := fun m => if @id Bool m = true then w else 0
  cap := by intro m; cases m; exact h; exact Nat.zero_le _
  cover := by
    intro m u
    change (if @id Bool u = true then 0 else w) ≤ (if @id Bool m = true then w else 0) + (if m || u then 0 else w)
    cases m <;> cases u <;> simp

variable {x y : Tree} {u : x.node.c.State} {v : y.node.c.State} {k i j : Nat}

def serialWeights (ordered : Bool) (p : Allocation x u k) (q : Allocation y v k) :
    Allocation (serial ordered x y) (u,v) k where
  rest := fun m => p.rest m.1 + q.rest m.2
  load := fun m => p.load m.1 + q.load m.2
  cap := by
    rintro ⟨m,r⟩
    change p.rest m + q.rest r ≤ k * (x.remain u m + y.remain v r)
    rw [Nat.mul_add]
    exact Nat.add_le_add (p.cap m) (q.cap r)
  cover := by
    rintro ⟨m,r⟩ ⟨a,b⟩
    change p.rest a + q.rest b ≤ p.load m + q.load r +
      (p.rest (x.join m a) + q.rest (y.join r b))
    have := p.cover m a
    have := q.cover r b
    omega

def batchWeights (p : Allocation x u i) (q : Allocation y v j) :
    Allocation (batch x y) (u,v) (i+j) where
  rest := fun m => p.rest m.1 + q.rest m.2
  load := fun m => p.load m.1 + q.load m.2
  cap := by
    rintro ⟨m,r⟩
    change p.rest m + q.rest r ≤ (i+j)*max (x.remain u m) (y.remain v r)
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans (p.cap m) (Nat.mul_le_mul_left i (Nat.le_max_left _ _)))
      (Nat.le_trans (q.cap r) (Nat.mul_le_mul_left j (Nat.le_max_right _ _)))
  cover := by
    rintro ⟨m,r⟩ ⟨a,b⟩
    change p.rest a + q.rest b ≤ p.load m + q.load r +
      (p.rest (x.join m a) + q.rest (y.join r b))
    have := p.cover m a
    have := q.cover r b
    omega

variable {L Q : Type} (a : Network x L Q) (s : Nat)

/-- An action can spend saved credit and carry forward unused price.
For a trivial credit function this is just a per-document inequality. -/
def affordable {k : Nat} (p : Allocation x u k) (D : Nat) (credit : L → Nat) :=
  ∀ l q, a.allowed l q →
    p.load (a.scope l q) + credit (a.move l q) ≤ D * a.price l q + credit l

theorem along (p : Allocation x u k) (D : Nat) (credit : L → Nat)
    (h : affordable a p D credit) (l : L) (path : List Q) (ok : legal a l path) :
    p.rest x.nil ≤ D * bill a l path + credit l + p.rest (seen a l path) := by
  induction path generalizing l with
  | nil =>
    rw [seen]
    omega
  | cons q path ih =>
    rw [legal] at ok
    have hq := h l q ok.1
    have sub := ih _ ok.2
    have covered := p.cover (a.scope l q) (seen a (a.move l q) path)
    rw [bill,seen,Nat.mul_add]
    omega

/-- A lower certificate against all adaptive interleavings. Any nonzero
credit in the starting state is subtracted once. -/
theorem lower (D : Nat) (p : Allocation x u (D*s)) (credit : L → Nat)
    (h : affordable a p D credit) (l : L) (n : Nat) (plan : feasible a s u l n) :
    D*s + p.rest x.nil ≤ D*n + credit l := by
  obtain ⟨path,ok,hp⟩ := (BundleTree.optimum a s u l n).mp plan
  have walk := along a p D credit h l path ok
  have terminal := p.cap (seen a l path)
  have scaled := Nat.mul_le_mul_left D hp
  unfold price at scaled
  rw [Nat.mul_add,← Nat.mul_assoc D s,Nat.mul_add (D*s),Nat.mul_one] at scaled
  omega

theorem static_lower (D : Nat) (p : Allocation x u (D*s))
    (h : ∀ l q, a.allowed l q → p.load (a.scope l q) ≤ D * a.price l q)
    (l : L) (n : Nat) (plan : feasible a s u l n) :
    D*s + p.rest x.nil ≤ D*n :=
  lower a s D p (fun _ => 0) h l n plan

/-!
## An unbounded gap for myopic selection

There are two independent blocks, each with q+1 possible values. Each
submission reports the names of all wrong blocks for unit cost. Either
block can be learned exactly for p. With tied bottlenecks, the first read
alone gives no reduction at all. The pair can have arbitrarily large value.
-/

def block (q : Nat) := Hierarchy.leaf (Fin (q+1)) false
def pair (q : Nat) := batch (leaf (block q)) (leaf (block q))
def pool (q : Nat) : (block q).c.State := Diagnostics.fullPool (q+1) (Nat.succ_pos _)
def start (q : Nat) : (pair q).node.c.State := (pool q, pool q)

def docs (q p : Nat) : Network (pair q) Unit Bool where
  allowed _ _ := True
  move _ _ := ()
  price _ _ := p
  scope _ b := (b,!b)

theorem ranks (q : Nat) : (block q).c.rank (pool q) = q := by
  change (Diagnostics.fullPool (q+1) (Nat.succ_pos _)).values.length - 1 = q
  simp [Diagnostics.fullPool,Diagnostics.indices]

theorem skip (q p : Nat) : price (docs q p) 1 (start q) () [] = 1 + q := by
  change 0 + 1 * (1 + max ((block q).c.rank (pool q)) ((block q).c.rank (pool q))) = _
  rw [ranks]
  omega

theorem one (q p : Nat) (b : Bool) : price (docs q p) 1 (start q) () [b] = p + (1 + q) := by
  cases b
  · change p + 1 * (1 + max ((block q).c.rank (pool q)) 0) = _
    rw [ranks]
    omega
  · change p + 1 * (1 + max 0 ((block q).c.rank (pool q))) = _
    rw [ranks]
    omega

theorem two (q p : Nat) : price (docs q p) 1 (start q) () [true,false] = p + p + 1 := by
  rfl

/-- A matching scaled certificate. At scale D=2 each child has one unit
of scale, and can carry at most q. Either read can carry at most 2p. -/
def half (q p : Nat) : Allocation (leaf (block q)) (pool q) 1 :=
  single (block q) (pool q) 1 (min q (2*p)) (by rw [ranks,Nat.one_mul]; omega)

def both (q p : Nat) : Allocation (pair q) (start q) (2*1) :=
  batchWeights (i := 1) (j := 1) (half q p) (half q p)

theorem exact_pair (q p n : Nat) :
    feasible (docs q p) 1 (start q) () n ↔ 1 + min q (2*p) ≤ n := by
  constructor
  · intro h
    have bound : ∀ l b, (docs q p).allowed l b →
        (both q p).load ((docs q p).scope l b) ≤ 2*(docs q p).price l b := by
      intro l b _
      cases b
      · change 0 + min q (2*p) ≤ 2*p
        omega
      · change min q (2*p) + 0 ≤ 2*p
        omega
    have low := static_lower (docs q p) 1 2 (both q p) bound () n h
    change 2 + (min q (2*p) + min q (2*p)) ≤ 2*n at low
    omega
  · intro h
    rw [BundleTree.optimum]
    by_cases cheaper : q ≤ 2*p
    · exact ⟨[],trivial,by rw [skip]; omega⟩
    · exact ⟨[true,false],⟨trivial,trivial,trivial⟩,by rw [two]; omega⟩

/-- For every positive K, rejecting reads without an immediate cost decrease
makes the chosen cost more than K times optimal. -/
theorem myopic_gap (K : Nat) (pos : 0 < K) :
    let q := 3*K
    (∀ n, feasible (docs q 1) 1 (start q) () n ↔ 3 ≤ n) ∧
    (∀ b, price (docs q 1) 1 (start q) () [] < price (docs q 1) 1 (start q) () [b]) ∧
    K*3 < price (docs q 1) 1 (start q) () [] := by
  dsimp only
  refine ⟨fun n => ?_, fun b => ?_, ?_⟩
  · rw [exact_pair]; omega
  · rw [skip,one]; omega
  · rw [skip]; omega

end BundlePrices
