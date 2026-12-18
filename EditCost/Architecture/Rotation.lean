import EditCost.Information.Obligations
import EditCost.Foundations.Behavior

/-!
Repeated assurance for a fixed universe of probes.

Every run must cover a mandatory family. Over a cycle, every probe must be
observed at least once, protecting against a persistent surprise confined to
a single probe. We count clean-path executions, including duplicate probes.
An arbitrary deterministic exact adaptive tree induces such a cover by
Obligations.path_covers. Conversely the suites may be run in order.
-/
namespace Rotation

open Obligations
variable {Q A B : Type}
variable (m : Model Q A B)

/-- An arbitrary subset of queries is charged in the packing argument, leaving
the other queries uncharged. Per-run budgets still bound the full count. -/
def charge (inside : Q → Bool) : Model Q A B :=
  {m with price := fun q => if inside q then 1 else 0}

theorem partition (inside : Q → Bool) (s : List Q) :
    cost (charge m inside) s + (s.filter (fun q => !inside q)).length = s.length := by
  induction s with
  | nil => rfl
  | cons q qs ih =>
    cases h : inside q <;> simp [cost,charge,h] at * <;> omega

variable [DecidableEq A]

theorem same_missed (inside : Q → Bool) (b : B) (s : List Q) :
    missed (charge m inside) b s = missed m b s := by
  induction s with
  | nil => rfl
  | cons q qs ih =>
    simp only [missed,ih]
    rfl

def Adequate (bs : List B) (k : Nat) (ss : List (List Q)) :=
  ∀ s ∈ ss, s.length ≤ k ∧ Covers m bs s

theorem capacity {inside : Q → Bool} {bs : List B} {k : Nat} {w : B → Nat}
    (dual : Packing (charge m inside) bs w 1)
    (ss : List (List Q)) (ok : Adequate m bs k ss) :
    (ss.flatten.filter (fun q => !inside q)).length ≤ ss.length * (k-total bs w) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨size,cover⟩ := ok s (List.mem_cons_self ..)
    have hi := ih (fun z hz => ok z (List.mem_cons_of_mem s hz))
    have lower := packing_bound (charge m inside) dual s
    have z : uncovered (charge m inside) bs w s = 0 := by
      apply mass_zero
      intro b hb
      rw [same_missed];exact cover b hb
    rw [z, Nat.add_zero,Nat.one_mul] at lower
    have h := partition m inside s
    rw [List.flatten_cons,List.filter_append,List.length_append,List.length_cons,Nat.succ_mul]
    omega

/-- Any list of distinct outside probes which the cycle promises to
visit needs a slot beyond the packed part of at least one run. -/
theorem reserve [DecidableEq Q] {inside : Q → Bool} {bs : List B} {k : Nat} {w : B → Nat}
    (dual : Packing (charge m inside) bs w 1)
    (ss : List (List Q)) (ok : Adequate m bs k ss)
    (outside : List Q) (uniq : outside.Nodup)
    (away : ∀ q ∈ outside, inside q = false)
    (complete : ∀ q ∈ outside, q ∈ ss.flatten) :
    outside.length ≤ ss.length * (k-total bs w) := by
  refine Nat.le_trans (Behavior.length_of_cover uniq ?_) (capacity m dual ss ok)
  intro q hq
  exact List.mem_filter.mpr ⟨complete q hq,by simp [away q hq]⟩

theorem check {bs : List B} {k : Nat} {ss : List (List Q)}
    (h : ss.all (fun s => decide (s.length ≤ k) &&
      bs.all (fun b => !missed m b s)) = true) :
    Adequate m bs k ss := by
  intro s hs
  have hit := List.all_eq_true.mp h s hs
  simp at hit
  exact hit

end Rotation
