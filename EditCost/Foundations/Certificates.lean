import Std

/-!
# An observation bound for arbitrary sets of acceptable patches

A world need not have a unique correct patch. A virtual answer vector can be
inconsistent with every world. A certificate for this vector selects a patch
and a bundle of queries so that every world agreeing on those answers accepts
the patch. The empty consistency class is allowed. Costs are natural numbers
and answers can have any nonempty type. The result counts observations only.

This is a relation-valued version of the extended teaching dimension /
majority-halving method (Hegedus, Hanneke; see also Katz-Samuels et al.).
-/
namespace Evidence

variable {W Q A P : Type}

structure Game (W Q A P : Type) where
  obs : W → Q → A
  price : Q → Nat
  valid : W → P → Prop

inductive Tree (Q A P : Type) where
  | output (p : P)
  | query (q : Q) (k : A → Tree Q A P)

def run (a : Q → A) : Tree Q A P → P
  | .output p => p
  | .query q k => run a (k (a q))

def path (a : Q → A) : Tree Q A P → List Q
  | .output _ => []
  | .query q k => q :: path a (k (a q))

def bill (price : Q → Nat) (qs : List Q) := (qs.map price).sum

variable (g : Game W Q A P)

def Solves (ws : List W) (t : Tree Q A P) (d : Nat) :=
  (∀ w ∈ ws, g.valid w (run (g.obs w) t)) ∧
    ∀ a, bill g.price (path a t) ≤ d

/-- For *every* virtual answer vector, the best possible explanatory bundle
can certify an acceptable output at price at most c. -/
def Cert (ws : List W) (c : Nat) :=
  ∀ a : Q → A, ∃ (qs : List Q) (p : P), bill g.price qs ≤ c ∧
    ∀ w ∈ ws, (∀ q ∈ qs, g.obs w q = a q) → g.valid w p

theorem consistent (t : Tree Q A P) (a b : Q → A)
    (h : ∀ q ∈ path a t, b q = a q) : run b t = run a t := by
  induction t with
  | output p => rfl
  | query q k ih =>
    rw [run, run, h q (by simp [path])]
    exact ih (a q) (fun u hu => h u (List.mem_cons_of_mem q hu))

theorem necessary (ws : List W) (t : Tree Q A P) (d : Nat) (h : Solves g ws t d) :
    Cert g ws d := by
  intro a
  refine ⟨path a t, run a t, h.2 a, ?_⟩
  intro w hw he
  rw [← consistent t a (g.obs w) he]
  exact h.1 w hw

/-- Pruning infeasible answer branches incurs no cost. Thus the all-answer
budget in Solves has no effect on the optimal worst feasible cost. -/
theorem prune [Nonempty P] (t : Tree Q A P) (ws : List W) (d : Nat)
    (ok : ∀ w ∈ ws, g.valid w (run (g.obs w) t))
    (cost : ∀ w ∈ ws, bill g.price (path (g.obs w) t) ≤ d) :
    ∃ u, Solves g ws u d := by
  classical
  induction t generalizing ws d with
  | output p => exact ⟨.output p, ok, fun _ => Nat.zero_le _⟩
  | query q k ih =>
    by_cases e : ws = []
    · subst ws
      exact ⟨.output (Classical.choice (inferInstance : Nonempty P)), by simp [Solves, path, bill]⟩
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil ws e
    have hd := cost w hw
    simp only [bill, path, List.map_cons, List.sum_cons] at hd
    let sub (x : A) := ws.filter (fun v => decide (g.obs v q = x))
    have next (x : A) : ∃ u, Solves g (sub x) u (d - g.price q) := by
      apply ih x
      · intro v hv
        simp [sub] at hv
        have h := ok v hv.1
        rwa [run, hv.2] at h
      · intro v hv
        simp [sub] at hv
        have h := cost v hv.1
        simp only [path, hv.2, bill, List.map_cons, List.sum_cons] at h
        unfold bill
        omega
    let pick (x : A) := Classical.choose (next x)
    refine ⟨.query q pick, ?_, ?_⟩
    · intro v hv
      rw [run]
      exact (Classical.choose_spec (next (g.obs v q))).1 v (by simp [sub,hv])
    · intro a
      have hc : bill g.price (path a (pick (a q))) ≤ d - g.price q :=
        (Classical.choose_spec (next (a q))).2 a
      simp only [path, bill, List.map_cons, List.sum_cons] at *
      omega

noncomputable def part (ws : List W) (q : Q) (x : A) : List W := by
  classical
  exact ws.filter (fun w => decide (g.obs w q = x))

theorem mem_part (ws : List W) (q : Q) (x : A) (w : W) :
    w ∈ part g ws q x ↔ w ∈ ws ∧ g.obs w q = x := by
  classical
  simp [part]

theorem two_parts (ws : List W) (q : Q) {x y : A} (h : x ≠ y) :
    (part g ws q x).length + (part g ws q y).length ≤ ws.length := by
  classical
  induction ws with
  | nil => simp [part]
  | cons w ws ih =>
    unfold part at *
    by_cases a : g.obs w q = x
    · have b : g.obs w q ≠ y := fun e => h (a.symm.trans e)
      simp [List.filter_cons,a,b,h,h.symm]; omega
    · by_cases b : g.obs w q = y <;> simp [List.filter_cons,a,b,h,h.symm] <;> omega

theorem majority [Nonempty A] (ws : List W) : ∃ a : Q → A, ∀ q x, x ≠ a q →
    (part g ws q x).length * 2 ≤ ws.length := by
  classical
  have pick (q : Q) : ∃ y, ∀ x, x ≠ y → (part g ws q x).length * 2 ≤ ws.length := by
    by_cases h : ∃ y, ws.length < (part g ws q y).length * 2
    · obtain ⟨y,hy⟩ := h
      refine ⟨y, fun x hx => ?_⟩
      have := two_parts g ws q hx
      omega
    · exact ⟨Classical.choice (inferInstance : Nonempty A), fun x _ => Nat.le_of_not_lt (fun e => h ⟨x,e⟩)⟩
  exact ⟨fun q => Classical.choose (pick q), fun q => Classical.choose_spec (pick q)⟩

/-- One certificate audit, using a fallback only at the first mismatch.
The fallback may conservatively forget all earlier observations. -/
theorem audit (ws : List W) (a : Q → A) (p : P) (qs : List Q) (d : Nat)
    (ok : ∀ w ∈ ws, (∀ q ∈ qs, g.obs w q = a q) → g.valid w p)
    (fallback : ∀ q x, x ≠ a q → ∃ t, Solves g (part g ws q x) t d) :
    ∃ t, Solves g ws t (bill g.price qs + d) := by
  classical
  induction qs generalizing ws with
  | nil =>
    exact ⟨.output p, fun w hw => ok w hw (by simp), fun _ => Nat.zero_le _⟩
  | cons q qs ih =>
    have recok : ∀ w ∈ part g ws q (a q),
        (∀ z ∈ qs, g.obs w z = a z) → g.valid w p := by
      intro w hw he
      obtain ⟨hw,hh⟩ := (mem_part g _ _ _ _).mp hw
      apply ok w hw
      intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · exact hz.symm ▸ hh
      · exact he z hz
    obtain ⟨rest,hr⟩ := ih (part g ws q (a q)) recok (by
      intro z x hx
      obtain ⟨u,hu⟩ := fallback z x hx
      refine ⟨u, ?_, hu.2⟩
      intro w hw
      simp only [mem_part] at hw
      exact hu.1 w ((mem_part g _ _ _ _).mpr ⟨hw.1.1,hw.2⟩))
    have branch (x : A) : ∃ u, Solves g (part g ws q x) u (bill g.price qs + d) := by
      by_cases e : x = a q
      · rw [e]; exact ⟨rest,hr⟩
      · obtain ⟨u,hu⟩ := fallback q x e
        exact ⟨u, hu.1, fun b => Nat.le_trans (hu.2 b) (Nat.le_add_left _ _)⟩
    let k (x : A) := Classical.choose (branch x)
    refine ⟨.query q k, ?_, ?_⟩
    · intro w hw
      rw [run]
      exact (Classical.choose_spec (branch (g.obs w q))).1 w
        ((mem_part g _ _ _ _).mpr ⟨hw,rfl⟩)
    · intro b
      have hc : bill g.price (path b (k (b q))) ≤ bill g.price qs + d :=
        (Classical.choose_spec (branch (b q))).2 b
      simp only [path, bill, List.map_cons, List.sum_cons] at hc ⊢
      omega

/-- If there are fewer than 2^(h+1) worlds, h rounds of certification
suffice. A singleton requires no probe. No distinctness of rows is needed. -/
theorem sufficient [Nonempty A] (ws : List W) {c h : Nat} (cert : Cert g ws c)
    (size : ws.length < 2^(h+1)) : ∃ t, Solves g ws t (c*h) := by
  induction h generalizing ws with
  | zero =>
    have uniform : ∃ a : Q → A, ∀ w ∈ ws, g.obs w = a := by
      cases ws with
      | nil => exact ⟨fun _ => Classical.choice (inferInstance : Nonempty A), by simp⟩
      | cons w tail =>
        have emp : tail.length = 0 := by simp at size; omega
        rw [List.length_eq_zero_iff.mp emp]
        exact ⟨g.obs w, by simp⟩
    obtain ⟨a,ha⟩ := uniform
    obtain ⟨qs,p,_,ok⟩ := cert a
    exact ⟨.output p, fun w hw => ok w hw (fun q _ => congrFun (ha w hw) q),
      fun _ => Nat.zero_le _⟩
  | succ h ih =>
    obtain ⟨a,ha⟩ := majority g ws
    obtain ⟨qs,p,low,ok⟩ := cert a
    obtain ⟨u,hu⟩ := audit g ws a p qs (c*h) ok (by
      intro q x hx
      apply ih
      · intro b
        obtain ⟨zs,r,hz,hv⟩ := cert b
        exact ⟨zs,r,hz,fun w hw => hv w ((mem_part g _ _ _ _).mp hw).1⟩
      · have half := ha q x hx
        rw [Nat.pow_succ 2 (h+1)] at size
        omega)
    refine ⟨u,hu.1,fun b => Nat.le_trans (hu.2 b) ?_⟩
    rw [Nat.mul_succ]
    omega

theorem log_bound [Nonempty A] (ws : List W) {c : Nat} (cert : Cert g ws c) :
    ∃ t, Solves g ws t (c * Nat.log2 ws.length) := by
  apply sufficient g ws cert
  exact Nat.lt_log2_self

end Evidence
