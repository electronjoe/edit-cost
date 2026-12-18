import EditCost.Scaling.Chain

/-!
## The cost of losing both sources of help

Use a common denominator M. Let p be the probability of an open edge.
Let d be the probability that neither help source works at a site,
independent across sites and of the edges. Write a/M = p*d and c/M = 1-p.
For a nonnegative reward f(width) on blocks where neither help source
is available, the expected total reward over n+1 sites is

    d * (head a c M n f + rest a c M n f) / M^n.

The report derives this recurrence by conditioning on the first vertex.
The initial d is factored out. This file checks the comparison theorem for
that recurrence, and identifies the reference side with Chain.moment over
actual Boolean edge strings. Set b=M-a. The closed-edge factors c/b can
appear at most twice for a single block. This is the reason for a square,
even for a very long chain. The comparison works for arbitrary rewards.
-/
namespace Backup
open Chain (moment lastLength finished rank F)

def head (a c M : Nat) : Nat → (Nat → Nat) → Nat
  | 0, f => f 1
  | n+1, f => a * head a c M n (fun w => f (w+1)) + c * (M^n * f 1)

def rest (a c M : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => M * rest a c M n f + c * head a c M n f

def total (a c M n : Nat) (f : Nat → Nat) := head a c M n f + rest a c M n f

theorem head_le (a c b M n : Nat) (h : c ≤ b) (f : Nat → Nat) :
    head a c M n f ≤ head a b M n f := by
  induction n generalizing f with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [head,head]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (Nat.mul_le_mul_right _ h)

theorem total_le (a c b M n : Nat) (h : c ≤ b) (f : Nat → Nat) :
    total a c M n f ≤ total a b M n f := by
  refine Nat.add_le_add (head_le a c b M n h f) ?_
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [rest,rest]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul h (head_le a c b M n h f))

theorem head_lower (a c b M n : Nat) (h : c ≤ b) (f : Nat → Nat) :
    c * head a b M n f ≤ b * head a c M n f := by
  induction n generalizing f with
  | zero => exact Nat.mul_le_mul_right _ h
  | succ n ih =>
    rw [head, head, Nat.mul_add, Nat.mul_add]
    apply Nat.add_le_add
    · rw [Nat.mul_left_comm c a,Nat.mul_left_comm b a]
      exact Nat.mul_le_mul_left _ (ih _)
    · exact Nat.le_of_eq (by ac_rfl)

theorem total_lower (a c b M n : Nat) (h : c ≤ b) (f : Nat → Nat) :
    c^2 * total a b M n f ≤ b^2 * total a c M n f := by
  unfold total
  rw [Nat.mul_add,Nat.mul_add]
  apply Nat.add_le_add
  · rw [Nat.pow_two,Nat.pow_two, Nat.mul_assoc, Nat.mul_assoc b]
    exact Nat.mul_le_mul h (head_lower a c b M n h f)
  · induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [rest, rest,Nat.mul_add,Nat.mul_add]
      apply Nat.add_le_add
      · rw [Nat.mul_left_comm _ M,Nat.mul_left_comm (b^2) M]
        exact Nat.mul_le_mul_left _ ih
      · rw [Nat.pow_two,Nat.pow_two]
        calc
          _ = (c*b)*(c*head a b M n f) := by ac_rfl
          _ ≤ (c*b)*(b*head a c M n f) := Nat.mul_le_mul_left _ (head_lower a c b M n h f)
          _ = _ := by ac_rfl

theorem no_backup_head (a b n : Nat) (f : Nat → Nat) :
    moment a b n (fun es => f (lastLength es)) = head a b (a+b) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have const : moment a b n (fun _ => f 1) = (a+b)^n * f 1 := by
      simpa only [Nat.mul_one,Nat.one_mul,Chain.mass,Nat.mul_comm] using Chain.scale a b n (f 1) (fun _ => 1)
    rw [moment,head]
    simp only [lastLength]
    rw [Chain.linear,Chain.scale,Chain.scale,const,← ih (fun w => f (w+1))]

theorem no_backup_rest (a b n : Nat) (f : Nat → Nat) :
    moment a b n (fun es => ((finished es).map f).sum) = rest a b (a+b) n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [moment,rest]
    simp only [finished,List.map_cons,List.sum_cons]
    rw [Chain.linear,Chain.scale,Chain.scale,Chain.linear,ih,no_backup_head,Nat.add_mul,Nat.mul_add]
    omega

theorem reference (a b n : Nat) :
    F a b n = total a b (a+b) n (fun w => 2^w - 1) := by
  unfold F total
  change moment a b n (fun es => rank es) = _
  simp only [rank, Chain.blocks, List.map_cons, List.sum_cons]
  rw [Chain.linear,← no_backup_head,← no_backup_rest]

theorem sandwich (a c b n : Nat) (h : c ≤ b) :
    let Z := total a c (a+b) n (fun w => 2^w - 1)
    c^2 * F a b n ≤ b^2 * Z ∧ Z ≤ F a b n := by
  dsimp only
  rw [reference]
  exact ⟨total_lower a c b (a+b) n h _, total_le a c b (a+b) n h _⟩

end Backup
