import Std

/-!
## What is the value of installing access?

With additive failure costs, a fixed route removes the sum of the
penalties of the disclosed sites. Subtract the route cost. Improving
feedback by lowering every penalty cannot increase the best saving from
installing the entire menu relative to *no* reads. The menu may include
arbitrary overlaps and prerequisites. It must be the same in both cases.
This does not assert a diminishing return for one route when competing
routes are already available, or for maximum-based validators.
-/
namespace Value

variable {I P : Type}

def total (idx : List I) (penalty : I → Nat) := (idx.map penalty).sum

def left (idx : List I) (penalty : I → Nat) (seen : I → Bool) :=
  total idx fun i => if seen i then 0 else penalty i

def saved (idx : List I) (penalty : I → Nat) (seen : I → Bool) :=
  total idx fun i => if seen i then penalty i else 0

theorem split (idx : List I) (r : I → Nat) (m : I → Bool) :
    left idx r m + saved idx r m = total idx r := by
  induction idx with
  | nil => rfl
  | cons i idx ih =>
    simp only [left,saved,total,List.map_cons,List.sum_cons] at *
    cases h : m i <;> simp only [h,↓reduceIte,Bool.false_eq_true] <;> omega

theorem monotone (idx : List I) {r t : I → Nat} (h : ∀ i, t i ≤ r i)
    (m : I → Bool) : saved idx t m ≤ saved idx r m := by
  induction idx with
  | nil => exact Nat.le_refl _
  | cons i idx ih =>
    simp only [saved,total,List.map_cons,List.sum_cons] at *
    apply Nat.add_le_add _ ih
    split
    · exact h i
    · exact Nat.le_refl _

variable (idx : List I) (bill : P → Nat) (seen : P → I → Bool)

def optimal (r : I → Nat) (s cost : Nat) : Prop :=
  (∃ p, cost = s + bill p + left idx r (seen p)) ∧
  (∀ p, cost ≤ s + bill p + left idx r (seen p))

/-- Compare the value of the whole access menu against no access. -/
theorem substitutes {r t : I → Nat} (h : ∀ i, t i ≤ r i)
    (s expensive cheap : Nat)
    (hr : optimal idx bill seen r s expensive)
    (ht : optimal idx bill seen t s cheap) :
    s + total idx t - cheap ≤ s + total idx r - expensive := by
  obtain ⟨p,hp⟩ := ht.1
  have a := hr.2 p
  have b := monotone idx h (seen p)
  have e := split idx t (seen p)
  have f := split idx r (seen p)
  omega

/-- On two parallel jobs, lowering only the second rank makes the
first job's read strictly more valuable. Let the ranks be (q,q) before
and (q,1) after. The only read resolves the first job at unit cost. -/
theorem batch_reversal (q : Nat) (h : 2 ≤ q) :
    let gain (k : Nat) := (1+max q k) - min (1+max q k) (2+k)
    gain q = 0 ∧ gain 1 = q-2 := by
  dsimp only
  omega

end Value
