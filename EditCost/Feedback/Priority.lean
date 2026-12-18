import Std

/-!
## Exactly when can a fixed priority order encode every full failure report?

Let the rows be the distinct nonempty failure reports. A test occurs in a
row precisely if it failed. A list of tests reports its first failing entry.
Such a list is lossless on those rows iff *every* nonempty subfamily of rows
has a test occurring in exactly one row. This gives a greedy recognition and
construction algorithm. Any such unique test works for the next step.
Once all rows are recognized, appending the other tests changes nothing.
-/
namespace Priority

variable {R T : Type} (f : R → T → Bool)

def first (r : R) : List T → Option T
  | [] => none
  | j :: js => if f r j then some j else first r js

def separates (s : List R) (order : List T) :=
  (∀ r ∈ s, first f r order ≠ none) ∧
  (∀ r ∈ s, ∀ t ∈ s, first f r order = first f t order → r = t)

def unique (s : List R) (r : R) (j : T) :=
  r ∈ s ∧ f r j = true ∧ ∀ t ∈ s, f t j = true → t = r

def peelable (s : List R) :=
  ∀ u : List R, u ⊆ s → u ≠ [] → ∃ r j, unique f u r j

theorem restrict {s u : List R} {js : List T} (sub : u ⊆ s)
    (h : separates f s js) : separates f u js :=
  ⟨fun r hr => h.1 r (sub hr),fun r hr t ht => h.2 r (sub hr) t (sub ht)⟩

theorem next (u : List R) (js : List T) (ne : u ≠ [])
    (h : separates f u js) : ∃ r j, unique f u r j := by
  induction js with
  | nil =>
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil u ne
    exact (h.1 r hr rfl).elim
  | cons j js ih =>
    by_cases found : ∃ r ∈ u, f r j = true
    · obtain ⟨r,hr,hit⟩ := found
      refine ⟨r,j,hr,hit,?_⟩
      intro t ht htj
      apply h.2 t ht r hr
      simp [first,hit,htj]
    · have skip (r) (hr : r ∈ u) : first f r (j::js) = first f r js := by
        have a : f r j ≠ true := fun v => found ⟨r,hr,v⟩
        simp [first,a]
      apply ih
      refine ⟨fun r hr => ?_, fun r hr t ht eq => ?_⟩
      · rw [← skip r hr]; exact h.1 r hr
      · exact h.2 r hr t ht (by rw [skip r hr,skip t ht,eq])

theorem necessary (s : List R) (js : List T) (h : separates f s js) :
    peelable f s := by
  intro u sub ne
  exact next f u js ne (restrict f sub h)

theorem member (r : R) (js : List T) (j : T)
    (h : first f r js = some j) : f r j = true := by
  induction js with
  | nil => contradiction
  | cons i is ih =>
    rw [first] at h
    split at h
    · rename_i hi
      cases h
      exact hi
    · exact ih h

theorem put {s : List R} {r : R} {j : T} {js : List T}
    (p : unique f s r j)
    (h : separates f (s.filter fun t => !(f t j)) js) :
    separates f s (j :: js) := by
  have live (t : R) (ht : t ∈ s) (no : f t j = false) :
      t ∈ s.filter (fun z => !(f z j)) := List.mem_filter.mpr ⟨ht,by simp [no]⟩
  constructor
  · intro t ht
    cases he : f t j
    · simpa [first,he] using h.1 t (live t ht he)
    · simp [first,he]
  · intro x hx y hy eq
    cases ax : f x j <;> cases ay : f y j <;> simp only [first,ax,ay,↓reduceIte,Bool.false_eq_true] at eq
    · exact h.2 x (live x hx ax) y (live y hy ay) eq
    · have bad := member f x js j eq
      simp [ax] at bad
    · have bad := member f y js j eq.symm
      simp [ay] at bad
    · exact (p.2.2 x hx ax).trans (p.2.2 y hy ay).symm

theorem sufficient (n : Nat) (s : List R) (len : s.length ≤ n) (h : peelable f s) :
    ∃ js, separates f s js ∧ js.length ≤ s.length := by
  induction n generalizing s with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (show s.length = 0 by omega)
    exact ⟨[], by simp [e,separates]⟩
  | succ n ih =>
    by_cases ne : s = []
    · exact ⟨[], by simp [ne,separates]⟩
    obtain ⟨r,j,p⟩ := h s (fun _ hx => hx) ne
    let u := s.filter (fun t => !(f t j))
    have sub : u ⊆ s := fun _ hm => (List.mem_filter.mp hm).1
    have lt : u.length < s.length := by
      apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
      intro eq
      have dead := List.length_filter_eq_length_iff.mp eq r p.1
      simp [p.2.1] at dead
    have ok : peelable f u := fun v sv vn => h v (fun _ hm => sub (sv hm)) vn
    obtain ⟨js,cost,lim⟩ := ih u (by omega) ok
    exact ⟨j::js,put f p cost,by simp only [List.length_cons]; omega⟩

theorem criterion (s : List R) :
    (∃ js, separates f s js) ↔ peelable f s := by
  constructor
  · exact fun ⟨js,h⟩ => necessary f s js h
  · intro h
    obtain ⟨js,ok,_⟩ := sufficient f s.length s (Nat.le_refl _) h
    exact ⟨js,ok⟩

end Priority
