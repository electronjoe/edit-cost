import Std

/-!
Exact three versus four action witness on the ten response rows of
datasets/repairs/active.json, program next_palindrome. Equal action costs.
The Python correspondence check verifies the following compression.

Proposal IDs 0..9 test the whole candidate behavior. On failure the first
unequal column is reported. Read ID 10 represents constant columns. Reads
11,12,13,14 are equivalent up to relabeling to columns 0,4,5,65 respectively.
Each other column has one of those partitions and cannot be a first mismatch.
An oracle gives one fixed target row. The final successful proposal is paid.
-/
namespace Palindrome

abbrev World := Fin 10
abbrev Query := Fin 15

/-- Per-column values, with zero denoting the reference output. -/
def cell (k x : Nat) : Nat :=
  if k == 11 && 8 ≤ x then x
  else if k == 12 && (x == 6 || x == 7) then x
  else if k == 13 && x == 5 then x
  else if k == 14 && (x ≤ 4 || 8 ≤ x) then x
  else 0

/-- Zero ends a successful submission. Read replies are offset by one so
they are never terminal. A rejection names the first differing read class. -/
def reply (q : Query) (x : World) : Nat :=
  if q.val ≥ 10 then cell q.val x.val + 1
  else if q.val == x.val then 0
  else if cell 11 q.val != cell 11 x.val then 11
  else if cell 12 q.val != cell 12 x.val then 12
  else if cell 13 q.val != cell 13 x.val then 13
  else 14

inductive Plan where
  | stop
  | act (q : Query) (next : Nat → Plan)

/-- Staging prohibits all reads after the first submitted patch. -/
def allowed (staged : Bool) (q r : Query) : Bool :=
  !staged || 10 ≤ q.val || r.val < 10

def wins (staged : Bool) (x : World) : Nat → Plan → Bool
  | 0, _ => false
  | _+1, .stop => false
  | n+1, .act q next =>
    let a := reply q x
    if a == 0 then true
    else match next a with
         | .stop => false
         | .act r f => allowed staged q r && wins staged x n (.act r f)

def Good (s : Bool) (n : Nat) (p : Plan) := ∀ x, wins s x n p = true

def toQ (i : Nat) : Query := ⟨i%15, Nat.mod_lt _ (by decide)⟩
def submit (i : Nat) : Plan := .act (toQ i) (fun _ => .stop)

def adaptive : Plan := .act 0 fun a => .act (toQ a) fun b => submit (b-1)
def stagedPlan : Plan :=
  .act 14 fun a => .act 12 fun b => .act 13 fun c => submit ((a-1)+(b-1)+(c-1))

theorem upper_three : Good false 3 adaptive := by
  unfold Good
  decide +kernel

theorem upper_four : Good true 4 stagedPlan := by
  unfold Good
  decide +kernel

def dodge (q : Query) : Nat :=
  if q.val ≥ 10 then 1 else if q.val ≥ 8 then 11
  else if q.val ≥ 6 then 12 else if q.val == 5 then 13 else 14

theorem dodge_live : ∀ q : Query, dodge q ≠ 0 := by decide +kernel

/-- The first reply leaves at least two targets. -/
theorem stubborn (q : Query) : ∃ x y : World,
    x ≠ y ∧ reply q x = dodge q ∧ reply q y = dodge q := by
  have h : ∀ q : Query, ¬∀ x y : World, ¬(x ≠ y ∧ reply q x = dodge q ∧ reply q y = dodge q) := by
    decide +kernel
  exact Classical.byContradiction fun ne => h q fun x y v => ne ⟨x,y,v⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- After the chosen reply every permitted second action still has an
ambiguous nonterminal reply. No assumption on ordering within the read phase. -/
theorem fork (q r : Query) (ok : allowed true q r = true) : ∃ x y : World,
    x ≠ y ∧ reply q x = dodge q ∧ reply q y = dodge q ∧
    reply r x ≠ 0 ∧ reply r x = reply r y := by
  have h : ∀ q r : Query, allowed true q r = true → ¬∀ x y : World,
      ¬(x ≠ y ∧ reply q x = dodge q ∧ reply q y = dodge q ∧
        reply r x ≠ 0 ∧ reply r x = reply r y) := by
    decide +kernel
  exact Classical.byContradiction fun ne => h q r ok fun x y v => ne ⟨x,y,v⟩

theorem unique : ∀ q : Query, ∀ x y : World, reply q x = 0 → reply q y = 0 → x = y := by
  decide +kernel

theorem step {s : Bool} {q : Query} {a n : Nat} {f : Nat → Plan} {x : World}
    (hx : wins s x (n+1) (.act q f) = true) (ans : reply q x = a) (nonzero : a ≠ 0) :
    ∃ r g, f a = .act r g ∧ allowed s q r = true ∧ wins s x n (.act r g) = true := by
  rw [wins, ans, if_neg (by simpa using nonzero : ¬(a == 0) = true)] at hx
  cases he : f a with
  | stop => simp [he] at hx
  | act r g =>
    rw [he] at hx
    exact ⟨r,g,rfl,Bool.and_eq_true _ _ |>.mp hx⟩

theorem impossible {p : Plan} {x y : World} {s : Bool}
    (ne : x ≠ y) (hx : wins s x 1 p = true) (hy : wins s y 1 p = true) : False := by
  cases p with
  | stop => simp [wins] at hx
  | act q f =>
    have hit : ∀ z, wins s z 1 (.act q f) = true → reply q z = 0 := by
      intro z h
      by_cases e : reply q z = 0
      · exact e
      obtain ⟨_,_,_,_,w⟩ := step h rfl e
      simp [wins] at w
    exact ne (unique q x y (hit x hx) (hit y hy))

theorem lower_three (p : Plan) : ¬ Good false 2 p := by
  intro h
  cases p with
  | stop => simpa [wins] using h 0
  | act q f =>
    obtain ⟨x,y,ne,ax,ay⟩ := stubborn q
    obtain ⟨_,_,e,_,u⟩ := step (h x) ax (dodge_live q)
    obtain ⟨_,_,d,_,v⟩ := step (h y) ay (dodge_live q)
    rw [← e] at u
    rw [← d] at v
    exact impossible ne u v

theorem lower_four (p : Plan) : ¬ Good true 3 p := by
  intro h
  cases p with
  | stop => simpa [wins] using h 0
  | act q f =>
    obtain ⟨x,_,_,ax,_⟩ := stubborn q
    obtain ⟨r,g,e,ok,_⟩ := step (h x) ax (dodge_live q)
    have next : ∀ z, reply q z = dodge q → wins true z 2 (.act r g) = true := by
      intro z a
      obtain ⟨_,_,d,_,w⟩ := step (h z) a (dodge_live q)
      rw [← e,d]
      exact w
    obtain ⟨i,j,ne,ai,aj,live,b⟩ := fork q r ok
    obtain ⟨_,_,a,_,u⟩ := step (next i ai) rfl live
    obtain ⟨_,_,d,_,v⟩ := step (next j aj) b.symm live
    rw [← a] at u
    rw [← d] at v
    exact impossible ne u v

theorem mono {s : Bool} {a b : Nat} {p : Plan} (le : a ≤ b) (h : Good s a p) :
    Good s b p := by
  intro x
  specialize h x
  induction a generalizing p b with
  | zero => simp [wins] at h
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases p with
      | stop => simp [wins] at h
      | act q f =>
        by_cases e : reply q x = 0
        · simp [wins,e]
        obtain ⟨r,g,d,ok,w⟩ := step h rfl e
        have u := ih (b := b) (p := Plan.act r g) (by omega) w
        rw [wins]
        simp only [e, beq_iff_eq, ↓reduceIte, d, ok, u, Bool.and_self]

theorem adaptive_optimum (b : Nat) : (∃ p, Good false b p) ↔ 3 ≤ b := by
  constructor
  · rintro ⟨p,h⟩
    exact Nat.le_of_not_lt fun l => lower_three p (mono (by omega) h)
  · exact fun le => ⟨adaptive,mono le upper_three⟩

theorem staged_optimum (b : Nat) : (∃ p, Good true b p) ↔ 4 ≤ b := by
  constructor
  · rintro ⟨p,h⟩
    exact Nat.le_of_not_lt fun l => lower_four p (mono (by omega) h)
  · exact fun le => ⟨stagedPlan,mono le upper_four⟩

end Palindrome
