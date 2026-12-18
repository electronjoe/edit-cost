import EditCost.Feedback.Parallel

/-!
# Composable validators with nested failure reporting

A whole patch has independent hidden component values. Every internal node
of a finite binary validation tree can use its own reporting rule.

* `serial true` reports the left child's failure first, otherwise the right's.
* `serial false` reports any one failing child, chosen adversarially.
* `batch` reports all failing children together, with silence meaning success.

A completed submission pays once, whatever the number of messages. The exact
worst-case number of submissions is obtained by evaluating the tree with
addition at serial nodes and maximum at batch nodes, using the local ranks
at its leaves, then adding one at the root. The entire composite is itself
a certified channel, allowing arbitrary nesting.

The theorem requires sound local responses, independent possible values
(a product, not a probabilistic assumption), and proposals that can combine
chosen component values freely. It says nothing about execution time per run.
-/

namespace Hierarchy

open Diagnostics (Channel Pool diagnostic charge)

/-- An exact local rank certificate with the ability to represent a known
state. A silent child in a batch has just confirmed its proposed value. -/
structure Node where
  c : Channel
  known : c.Value → c.State
  exact_value : ∀ x y, c.possible (known x) y ↔ y = x
  zero : ∀ x, c.rank (known x) = 0

def leaf (A : Type) [DecidableEq A] (correct : Bool) : Node where
  c := diagnostic A correct
  known := Pool.known
  exact_value := by
    intro x y
    change y ∈ [x] ↔ y = x
    simp
  zero := by
    intro x
    change charge correct 1 = 0
    simp [charge]

/-- With fixed order, a right-side response additionally certifies left-side
success. Without fixed order, the message gives no such guarantee. -/
def serialReply (ordered : Bool) (a b : Channel)
    (x q : a.Value × b.Value) : Sum a.Message b.Message → Prop
  | .inl d => a.reply x.1 q.1 d
  | .inr d => (ordered = true → x.1 = q.1) ∧ b.reply x.2 q.2 d

def serialAfter (a b : Channel) (s : a.State × b.State) :
    Sum a.Message b.Message → a.State × b.State
  | .inl d => (a.after s.1 d, s.2)
  | .inr d => (s.1, b.after s.2 d)

def serialChannel (ordered : Bool) (a b : Channel) : Channel where
  Value := a.Value × b.Value
  Message := Sum a.Message b.Message
  State := a.State × b.State
  possible s x := a.possible s.1 x.1 ∧ b.possible s.2 x.2
  reply := serialReply ordered a b
  truthful := by
    intro x q
    constructor
    · rintro ⟨d, hd⟩ eq
      cases d with
      | inl d => exact (a.truthful _ _).mp ⟨d, hd⟩ (congrArg Prod.fst eq)
      | inr d =>
        rw [serialReply] at hd
        exact (b.truthful _ _).mp ⟨d, hd.2⟩ (congrArg Prod.snd eq)
    · intro ne
      by_cases h : x.1 = q.1
      · have ne' : x.2 ≠ q.2 := fun he => ne (Prod.ext h he)
        obtain ⟨d, hd⟩ := (b.truthful _ _).mpr ne'
        exact ⟨.inr d, fun _ => h, hd⟩
      · obtain ⟨d, hd⟩ := (a.truthful _ _).mpr h
        exact ⟨.inl d, hd⟩
  rank s := a.rank s.1 + b.rank s.2
  pick s := (a.pick s.1, b.pick s.2)
  live s := ⟨a.live _, b.live _⟩
  after := serialAfter a b
  progress := by
    intro s x d hx hd
    cases d with
    | inl d =>
      obtain ⟨hm, hl⟩ := a.progress s.1 x.1 d hx.1 hd
      exact ⟨⟨hm, hx.2⟩, Nat.add_lt_add_right hl _⟩
    | inr d =>
      rw [serialReply] at hd
      obtain ⟨hm, hl⟩ := b.progress s.2 x.2 d hx.2 hd.2
      exact ⟨⟨hx.1, hm⟩, Nat.add_lt_add_left hl _⟩
  resist := by
    rintro ⟨s, t⟩ ⟨q, r⟩ pos
    change 0 < a.rank s + b.rank t at pos
    by_cases ha : 0 < a.rank s
    · obtain ⟨d, u, hu, keep⟩ := a.resist s q ha
      refine ⟨.inl d, (u,t), ?_, ?_⟩
      · change a.rank s + b.rank t ≤ a.rank u + b.rank t + 1
        omega
      · intro x hx
        obtain ⟨old, msg⟩ := keep x.1 hx.1
        exact ⟨⟨old, hx.2⟩, msg⟩
    · have only : ∀ x, a.possible s x → x = a.pick s := by
        intro x hx
        apply Classical.byContradiction
        intro ne
        obtain ⟨d, hd⟩ := (a.truthful x _).mpr ne
        have := (a.progress s x d hx hd).2
        omega
      by_cases he : a.pick s = q
      · obtain ⟨d, u, hu, keep⟩ := b.resist t r (by omega)
        refine ⟨.inr d, (s,u), ?_, ?_⟩
        · change a.rank s + b.rank t ≤ a.rank s + b.rank u + 1
          omega
        · intro x hx
          obtain ⟨old, msg⟩ := keep x.2 hx.2
          exact ⟨⟨hx.1, old⟩, fun _ => (only x.1 hx.1).trans he, msg⟩
      · obtain ⟨d, hd⟩ := (a.truthful _ _).mpr he
        refine ⟨.inl d, (s, t), Nat.le_succ _, ?_⟩
        intro x hx
        refine ⟨hx, ?_⟩
        change a.reply x.1 q d
        rw [only x.1 hx.1]
        exact hd

/-- Serial composition preserves exactness, even with a fixed reporting order. -/
def serial (ordered : Bool) (a b : Node) : Node where
  c := serialChannel ordered a.c b.c
  known x := (a.known x.1, b.known x.2)
  exact_value := by
    intro x y
    change a.c.possible (a.known x.1) y.1 ∧ b.c.possible (b.known x.2) y.2 ↔ y = x
    rw [a.exact_value, b.exact_value]
    exact ⟨fun h => Prod.ext h.1 h.2, fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
  zero := by
    intro x
    change a.c.rank (a.known x.1) + b.c.rank (b.known x.2) = 0
    rw [a.zero, b.zero]

theorem serial_rank (ordered : Bool) (a b : Node) (s : a.c.State) (t : b.c.State) :
    (serial ordered a b).c.rank (s,t) = a.c.rank s + b.c.rank t := rfl

theorem local_report (a : Channel) (x q : a.Value) :
    ∃ r, Parallel.says a x q r := by
  by_cases h : x = q
  · exact ⟨none, h⟩
  · obtain ⟨d, hd⟩ := (a.truthful _ _).mpr h
    exact ⟨some d, hd⟩

/-- A silent coordinate is now known, so it contributes zero rank. -/
def advance (a : Node) (s : a.c.State) : Option a.c.Message → a.c.State
  | none => a.known (a.c.pick s)
  | some d => a.c.after s d

theorem advance_lt (a : Node) (s : a.c.State) (x : a.c.Value) (d : Option a.c.Message)
    (hx : a.c.possible s x) (hd : Parallel.says a.c x (a.c.pick s) d) :
    a.c.possible (advance a s d) x ∧
      ((a.c.rank (advance a s d) = 0 ∧ x = a.c.pick s) ∨
        a.c.rank (advance a s d) < a.c.rank s) := by
  cases d with
  | none =>
    exact ⟨(a.exact_value _ _).mpr hd, .inl ⟨a.zero _, hd⟩⟩
  | some d =>
    obtain ⟨h, lt⟩ := a.c.progress s x d hx hd
    exact ⟨h, .inr lt⟩

def batchChannel (a b : Node) : Channel where
  Value := a.c.Value × b.c.Value
  Message := Option a.c.Message × Option b.c.Message
  State := a.c.State × b.c.State
  possible s x := a.c.possible s.1 x.1 ∧ b.c.possible s.2 x.2
  reply x q d := x ≠ q ∧ Parallel.says a.c x.1 q.1 d.1 ∧ Parallel.says b.c x.2 q.2 d.2
  truthful := by
    intro x q
    constructor
    · rintro ⟨_, he, _⟩
      exact he
    · intro he
      obtain ⟨l, hl⟩ := local_report a.c x.1 q.1
      obtain ⟨r, hr⟩ := local_report b.c x.2 q.2
      exact ⟨(l,r), he, hl, hr⟩
  rank s := max (a.c.rank s.1) (b.c.rank s.2)
  pick s := (a.c.pick s.1, b.c.pick s.2)
  live s := ⟨a.c.live _, b.c.live _⟩
  after s d := (advance a s.1 d.1, advance b s.2 d.2)
  progress := by
    rintro ⟨s,t⟩ ⟨x,y⟩ ⟨l,r⟩ ⟨hx,hy⟩ ⟨ne,hl,hr⟩
    obtain ⟨hx', ha⟩ := advance_lt a s x l hx hl
    obtain ⟨hy', hb⟩ := advance_lt b t y r hy hr
    refine ⟨⟨hx', hy'⟩, ?_⟩
    change max (a.c.rank (advance a s l)) (b.c.rank (advance b t r)) <
      max (a.c.rank s) (b.c.rank t)
    rcases ha with ⟨_,ex⟩ | _ <;> rcases hb with ⟨_,ey⟩ | _
    · exact False.elim (ne (Prod.ext ex ey))
    all_goals omega
  resist := by
    rintro ⟨s,t⟩ ⟨q,r⟩ pos
    change 0 < max (a.c.rank s) (b.c.rank t) at pos
    by_cases h : b.c.rank t ≤ a.c.rank s
    · obtain ⟨d, u, hu, keep⟩ := a.c.resist s q (by omega)
      obtain ⟨e, he⟩ := local_report b.c (b.c.pick t) r
      refine ⟨(some d,e), (u,b.known (b.c.pick t)), ?_, ?_⟩
      · change max (a.c.rank s) (b.c.rank t) ≤
          max (a.c.rank u) (b.c.rank (b.known (b.c.pick t))) + 1
        omega
      · rintro ⟨x,y⟩ ⟨hx,hy⟩
        obtain ⟨old,msg⟩ := keep x hx
        have eq : y = b.c.pick t := (b.exact_value _ _).mp hy
        subst y
        have ne := (a.c.truthful _ _).mp ⟨d,msg⟩
        exact ⟨⟨old,b.c.live _⟩, fun same => ne (congrArg Prod.fst same), msg, he⟩
    · obtain ⟨e, u, hu, keep⟩ := b.c.resist t r (by omega)
      obtain ⟨d, hd⟩ := local_report a.c (a.c.pick s) q
      refine ⟨(d,some e), (a.known (a.c.pick s),u), ?_, ?_⟩
      · change max (a.c.rank s) (b.c.rank t) ≤
          max (a.c.rank (a.known (a.c.pick s))) (b.c.rank u) + 1
        omega
      · rintro ⟨x,y⟩ ⟨hx,hy⟩
        obtain ⟨old,msg⟩ := keep y hy
        have eq : x = a.c.pick s := (a.exact_value _ _).mp hx
        subst x
        have ne := (b.c.truthful _ _).mp ⟨e,msg⟩
        exact ⟨⟨a.c.live _,old⟩, fun same => ne (congrArg Prod.snd same), hd, msg⟩

/-- Composite validator reporting both children simultaneously. -/
def batch (a b : Node) : Node where
  c := batchChannel a b
  known x := (a.known x.1, b.known x.2)
  exact_value := by
    intro x y
    change a.c.possible (a.known x.1) y.1 ∧ b.c.possible (b.known x.2) y.2 ↔ y = x
    rw [a.exact_value, b.exact_value]
    exact ⟨fun h => Prod.ext h.1 h.2, fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
  zero := by
    intro x
    change max (a.c.rank (a.known x.1)) (b.c.rank (b.known x.2)) = 0
    simp [a.zero, b.zero]

theorem batch_rank (a b : Node) (s : a.c.State) (t : b.c.State) :
    (batch a b).c.rank (s,t) = max (a.c.rank s) (b.c.rank t) := rfl

/-- A single top-level validator, with an arbitrary decision tree over the
joint message. The unit index carries no information. -/
def enough (a : Node) (s : a.c.State) (n : Nat) :=
  Diagnostics.enough (g := fun _ : Unit => a.c) (fun _ => s) n

theorem optimum (a : Node) (s : a.c.State) (n : Nat) :
    enough a s n ↔ 1 + a.c.rank s ≤ n := by
  unfold enough
  rw [Diagnostics.direct_sum [()] (by simp) (by simp)]
  simp [Diagnostics.total]

/-- Two concurrent jobs, each reporting only its first failure. All four
subtrees may themselves have arbitrarily nested reporting rules. -/
theorem two_jobs (a b c d : Node) (sa : a.c.State) (sb : b.c.State)
    (sc : c.c.State) (sd : d.c.State) (n : Nat) :
    enough (batch (serial true a b) (serial true c d)) ((sa,sb),(sc,sd)) n ↔
      1 + max (a.c.rank sa + b.c.rank sb) (c.c.rank sc + d.c.rank sd) ≤ n :=
  optimum _ _ _

end Hierarchy
