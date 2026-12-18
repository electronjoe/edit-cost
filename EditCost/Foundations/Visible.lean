import Std

/-!
# An exact optimization edit with fully visible source

The legacy decision computes a Boolean expression on configuration flags.
The proposed shortcut returns false. The editor must enable that shortcut
whenever it preserves the result on every supported configuration. The edit
language contains precisely one static Boolean switch.

The reduction below is structural. A signed test with a flag index is one
node. The size counts nodes, declared flags and the editable switch, with
unit cost for a reference. It does not count bytes of serialized indices.
The proofs make no assumption about an editor's running time.
-/

namespace Visible

abbrev Flags (k : Nat) := Fin k → Bool

structure Literal (k : Nat) where
  index : Fin k
  value : Bool

structure Clause (k : Nat) where
  first  : Literal k
  second : Literal k
  third  : Literal k

abbrev Formula (k : Nat) := List (Clause k)

variable {k : Nat}

def Holds (x : Flags k) (l : Literal k) : Prop := x l.index = l.value

def Satisfies (x : Flags k) (c : Clause k) : Prop :=
  Holds x c.first ∨ Holds x c.second ∨ Holds x c.third

def Sat (f : Formula k) : Prop := ∃ x : Flags k, ∀ c ∈ f, Satisfies x c

/-- A visible expression with fan-in at most two. -/
inductive Expr (k : Nat) where
  | yes
  | test (i : Fin k) (v : Bool)
  | both (left right : Expr k)
  | either (left right : Expr k)

def eval (x : Flags k) : Expr k → Bool
  | .yes => true
  | .test i v => x i == v
  | .both a b => eval x a && eval x b
  | .either a b => eval x a || eval x b

def nodes : Expr k → Nat
  | .yes | .test .. => 1
  | .both a b | .either a b => 1 + nodes a + nodes b

/-- The k declared flags, visible decision logic, and one edit slot. -/
def size (e : Expr k) : Nat := k + nodes e + 1

def emitLit (l : Literal k) : Expr k := .test l.index l.value

def emitClause (c : Clause k) : Expr k :=
  .either (emitLit c.first) (.either (emitLit c.second) (emitLit c.third))

def compile : Formula k → Expr k
  | [] => .yes
  | c :: cs => .both (emitClause c) (compile cs)

theorem eval_clause (x : Flags k) (c : Clause k) :
    eval x (emitClause c) = true ↔ Satisfies x c := by
  simp [Satisfies, Holds, emitClause, emitLit, eval]

theorem eval_compile (x : Flags k) (f : Formula k) :
    eval x (compile f) = true ↔ ∀ c ∈ f, Satisfies x c := by
  induction f with
  | nil => simp [compile, eval]
  | cons c cs ih => simp [compile, eval, eval_clause, ih]

theorem nodes_compile (f : Formula k) :
    nodes (compile f) = 6 * f.length + 1 := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [compile, nodes, emitClause, emitLit, ih, List.length_cons]
    omega

theorem size_compile (f : Formula k) :
    size (compile f) = k + 6 * f.length + 2 := by
  rw [size, nodes_compile]
  omega

theorem sparse_size (f : Formula k) (d : Nat) (h : f.length ≤ d * k) :
    size (compile f) ≤ (1 + 6 * d) * k + 2 := by
  rw [size_compile, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

/-- With the switch off, the original expression runs unchanged. -/
def run (e : Expr k) (enable : Bool) (x : Flags k) : Bool :=
  if enable then false else eval x e

def Preserves (e : Expr k) (support : Flags k → Prop) (enable : Bool) : Prop :=
  ∀ x, support x → run e enable x = eval x e

/-- An always-disabled answer preserves behavior but can violate the feature. -/
def Optimal (e : Expr k) (support : Flags k → Prop) (enable : Bool) : Prop :=
  Preserves e support enable ∧ (Preserves e support true → enable = true)

def allFlags : Flags k → Prop := fun _ => True

theorem optimal_on (e : Expr k) (s : Flags k → Prop) :
    Optimal e s true ↔ ¬ ∃ x, s x ∧ eval x e = true := by
  simp [Optimal, Preserves, run, eq_comm (a := false)]

theorem optimal_off (e : Expr k) (s : Flags k → Prop) :
    Optimal e s false ↔ ∃ x, s x ∧ eval x e = true := by
  have h : Optimal e s false ↔ ¬ Optimal e s true := by
    have hp : Preserves e s false := by simp [Preserves, run]
    simp [Optimal, hp]
  rw [h, optimal_on, Classical.not_not]

theorem optimal_true_iff_unsat (f : Formula k) :
    Optimal (compile f) allFlags true ↔ ¬ Sat f := by
  simp [optimal_on, allFlags, eval_compile, Sat]

theorem optimal_false_iff_sat (f : Formula k) :
    Optimal (compile f) allFlags false ↔ Sat f := by
  simp [optimal_off, allFlags, eval_compile, Sat]

/-- A uniform exact editor yields a 3-SAT decider by negating its single bit. -/
def solve (edit : Expr k → Bool) (f : Formula k) : Bool := !(edit (compile f))

theorem solve_correct (edit : Expr k → Bool)
    (correct : ∀ e, Optimal e allFlags (edit e)) (f : Formula k) :
    solve edit f = true ↔ Sat f := by
  have h := correct (compile f)
  unfold solve
  cases hb : edit (compile f) <;> rw [hb] at h
  · simp [(optimal_false_iff_sat f).mp h]
  · simp [(optimal_true_iff_unsat f).mp h]

/-! Equal wiring, different semantics. One outer guard combines complementary
tests of a flag. Choosing AND blocks every configuration. Choosing OR passes
the entire underlying expression. The child references are identical. -/

def guardExpr (i : Fin k) (useOr : Bool) (e : Expr k) : Expr k :=
  .both (if useOr then .either (.test i true) (.test i false)
                   else .both (.test i true) (.test i false)) e

theorem guard_size (i : Fin k) (op : Bool) (e : Expr k) :
    size (guardExpr i op e) = size e + 4 := by
  cases op <;> simp [size, guardExpr, nodes] <;> omega

theorem eval_guard (i : Fin k) (op : Bool) (e : Expr k) (x : Flags k) :
    eval x (guardExpr i op e) = (op && eval x e) := by
  cases op <;> cases h : x i <;> simp [guardExpr, eval, h]

theorem blocked_optimal (i : Fin k) (e : Expr k) (s : Flags k → Prop) :
    Optimal (guardExpr i false e) s true := by
  simp [optimal_on, eval_guard]

theorem passthrough_iff_unsat (i : Fin k) (f : Formula k) :
    Optimal (guardExpr i true (compile f)) allFlags true ↔ ¬ Sat f := by
  simp [optimal_on, eval_guard, allFlags, eval_compile, Sat]

/-- Forget only the connective at binary nodes. The ordered tree, the
identity of each referenced flag, and even every polarity remain visible. -/
def wiring : Expr k → Expr k
  | .yes => .yes
  | .test i v => .test i v
  | .both a b | .either a b => .both (wiring a) (wiring b)

theorem same_wiring (i : Fin k) (e : Expr k) :
    wiring (guardExpr i false e) = wiring (guardExpr i true e) := rfl

/-- Even with the signs of all tests, graph structure alone cannot determine
the patch. Take a constant-true body and change only its guard connective. -/
theorem no_wiring_editor (i : Fin k) (edit : Expr k → Bool) :
    ¬ ∀ e, Optimal e allFlags (edit (wiring e)) := by
  intro h
  have h₀ := h (guardExpr i false .yes)
  have h₁ := h (guardExpr i true .yes)
  have forced := h₀.2 (blocked_optimal i .yes allFlags).1
  rw [same_wiring] at forced
  rw [forced] at h₁
  apply (optimal_on _ _).mp h₁
  exact ⟨fun _ => false, trivial, by simp [eval_guard, eval]⟩

end Visible
