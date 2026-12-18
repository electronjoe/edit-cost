import Std

/-!
# Reading a finite repository and certifying a patch

A repository is a table of n directly accessible facts. A specification
may accept many patches. Reading every fact once suffices to run any
function of the complete table. We charge only the number of queries,
regardless of the size of a fact or cost of processing the table.
-/
namespace ReadOnce

inductive Plan (I V P : Type) where
  | done (patch : P)
  | read (i : I) (next : V → Plan I V P)

variable {I V P : Type}

def answer (x : I → V) : Plan I V P → P
  | .done p => p
  | .read i next => answer x (next (x i))

def trace (x : I → V) : Plan I V P → List I
  | .done _ => []
  | .read i next => i :: trace x (next (x i))

theorem agree (x y : I → V) (e : Plan I V P)
    (h : ∀ i ∈ trace x e, x i = y i) : answer x e = answer y e := by
  induction e with
  | done => rfl
  | read i next ih =>
    rw [trace] at h
    rw [answer, answer, ← h i (by simp)]
    exact ih _ (fun j hj => h j (by simp [hj]))

def Correct (ok : (I → V) → P → Prop) (e : Plan I V P) :=
  ∀ x, ok x (answer x e)

/-- Every repository that invalidates the chosen patch must differ
somewhere in the actual read trace. The patch need not be unique. -/
theorem certificate {ok : (I → V) → P → Prop} {e : Plan I V P}
    (hc : Correct ok e) (x y : I → V) (bad : ¬ ok y (answer x e)) :
    ∃ i ∈ trace x e, x i ≠ y i := by
  apply Classical.byContradiction
  intro h
  have same : ∀ i ∈ trace x e, x i = y i :=
    fun i hi => Classical.byContradiction fun ne => h ⟨i,hi,ne⟩
  rw [agree x y e same] at bad
  exact bad (hc y)

/-- Read all indices in the supplied order, then apply a given solver. -/
def collect : (n : Nat) → (Fin n → I) → ((Fin n → V) → P) → Plan I V P
  | 0, _, solve => .done (solve Fin.elim0)
  | n+1, ix, solve => .read (ix 0) fun v =>
      collect n (fun i => ix i.succ) (fun tail => solve (Fin.cases v tail))

theorem output (x : I → V) (n : Nat) (ix : Fin n → I) (solve : (Fin n → V) → P) :
    answer x (collect n ix solve) = solve (fun i => x (ix i)) := by
  induction n with
  | zero =>
    rw [collect, answer]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [collect, answer, ih]
    congr 1
    funext i
    cases i using Fin.cases <;> simp

theorem reads (x : I → V) (n : Nat) (ix : Fin n → I) (solve : (Fin n → V) → P) :
    (trace x (collect n ix solve)).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [collect, trace, List.length_cons, ih]

/-- The cost of a full-information solver is excluded. This construction
takes that solver as input and does not assume an efficient one exists. -/
theorem linear_cap {n : Nat} (ok : (Fin n → V) → P → Prop)
    (solve : (Fin n → V) → P) (hc : ∀ x, ok x (solve x)) :
    ∃ e : Plan (Fin n) V P, Correct ok e ∧ ∀ x, (trace x e).length = n := by
  refine ⟨collect n id solve, ?_, fun x => reads x n id solve⟩
  intro x
  rw [output]
  exact hc x

end ReadOnce
