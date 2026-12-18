import Std

/-!
## Exact decision procedure for finite hidden-world games

Each test drive or information request has a fixed natural cost. Replies can be
nondeterministic. In a fixed world, a nonterminal reply is legal iff allowed
by the game. A terminal success needs no continuation. A trajectory must end
in success, even if the target has already been identified. All questions stay
available after any history and the hidden state does not change.

Theorem 'exact' reduces arbitrary adaptive winning plans to a recurrence of
depth at most the number of listed worlds. It does not assume a product space,
a unique good proposal, or a binary feedback alphabet.
-/
namespace Bellman

structure Game (W Q A : Type) where
  price : Q → Nat
  possible : Q → W → A → Bool
  /- A true final-success bit is a legal terminal outcome. -/
  accepts : Q → W → Bool
  live : ∀ q w, accepts q w = true ∨ ∃ a, possible q w a = true

inductive Plan (Q A : Type) where
  | abort
  | act (q : Q) (rest : A → Plan Q A)

variable {W Q A : Type} (g : Game W Q A)

def wins : Plan Q A → W → Nat → Prop
  | .abort, _, _ => False
  | .act q next, w, b =>
      g.price q ≤ b ∧ ∀ a, g.possible q w a = true → wins (next a) w (b - g.price q)

def good (t : Plan Q A) (ws : List W) (b : Nat) :=
  ∀ w ∈ ws, wins g t w b

def keep (ws : List W) (q : Q) (a : A) := ws.filter fun w => g.possible q w a

def can : Nat → List W → Nat → Prop
  | 0, ws, _ => ws = []
  | fuel+1, ws, b => ws = [] ∨ ∃ q, g.price q ≤ b ∧
      ∀ a, (keep g ws q a).length < ws.length ∧
        can fuel (keep g ws q a) (b - g.price q)

theorem mono (t : Plan Q A) (w : W) {b k : Nat} (le : b ≤ k)
    (h : wins g t w b) : wins g t w k := by
  induction t generalizing b k with
  | abort => exact h
  | act q next ih =>
    rw [wins] at h ⊢
    exact ⟨Nat.le_trans h.1 le,fun a ha =>
      ih a (Nat.sub_le_sub_right le _) (h.2 a ha)⟩

theorem continuation (ws : List W) (b : Nat) (q : Q) (n : A → Plan Q A)
    (h : good g (.act q n) ws b) (a : A) :
    good g (n a) (keep g ws q a) (b-g.price q) := by
  intro w hm
  obtain ⟨mem,ans⟩ := List.mem_filter.mp hm
  have u := h w mem
  rw [wins] at u
  exact u.2 a ans

theorem empty (f b : Nat) : can g f [] b := by
  cases f with
  | zero => rfl
  | succ => exact Or.inl rfl

theorem necessary (t : Plan Q A) (ws : List W) (b fuel : Nat)
    (work : good g t ws b) (hf : ws.length ≤ fuel) : can g fuel ws b := by
  induction t generalizing ws b fuel with
  | abort =>
    cases ws with
    | nil => exact empty g _ _
    | cons w v => exact False.elim (work w (by simp))
  | act q next ih =>
    by_cases en : ws = []
    · rw [en]; exact empty g _ _
    have sub := continuation g ws b q next work
    by_cases nf : ∃ a, keep g ws q a = ws
    · obtain ⟨a,eq⟩ := nf
      apply ih a ws b fuel _ hf
      intro w hw
      exact mono g _ _ (Nat.sub_le _ _) (sub a w (by rw [eq]; exact hw))
    have cost : g.price q ≤ b := by
      obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil ws en
      have u := work w hw
      rw [wins] at u
      exact u.1
    cases fuel with
    | zero => exact (en (List.eq_nil_of_length_eq_zero (by omega))).elim
    | succ m =>
      refine Or.inr ⟨q,cost,?_⟩
      intro a
      have lt : (keep g ws q a).length < ws.length := by
        have le : (keep g ws q a).length ≤ ws.length := List.length_filter_le _ _
        apply Nat.lt_of_le_of_ne le
        intro eq
        apply nf
        exact ⟨a,List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp eq)⟩
      exact ⟨lt,ih a _ _ m (sub a) (by omega)⟩

theorem sufficient (f : Nat) (ws : List W) (b : Nat) (h : can g f ws b) :
    ∃ t, good g t ws b := by
  induction f generalizing ws b with
  | zero =>
    have : ws = [] := h
    exact ⟨.abort, by simp [good,this]⟩
  | succ f ih =>
    rw [can] at h
    rcases h with h|⟨q,price,rest⟩
    · exact ⟨.abort,by simp [good,h]⟩
    have sol : ∀ a, ∃ t, good g t (keep g ws q a) (b-g.price q) :=
      fun a => ih _ _ (rest a).2
    let n := fun a => Classical.choose (sol a)
    refine ⟨.act q n,?_⟩
    intro w mem
    rw [wins]
    exact ⟨price,fun a ha => Classical.choose_spec (sol a) w (List.mem_filter.mpr ⟨mem,ha⟩)⟩

theorem exact (ws : List W) (b : Nat) :
    (∃ t, good g t ws b) ↔ can g ws.length ws b := by
  exact ⟨fun ⟨t,h⟩ => necessary g t ws b _ h (Nat.le_refl _), sufficient g _ _ _⟩

end Bellman
