import FrontierResearch.Graph

namespace FrontierResearch.Graph
open T Observe Diagram
local infixl:72 " ⬝ " => T.ap

/-- Merging free labels does not erase a dependency on a local binder. -/
theorem shapeRen {r t d} (h : Shape d t) (a : ∀ i, i < d ↔ r i < d) :
    Shape d (ren r t) := by
  induction t generalizing d r with
  | v => trivial
  | lam _ ih =>
    apply ih h
    intro i
    cases i with
    | zero => exact Iff.rfl
    | succ i => exact Nat.succ_lt_succ_iff.trans ((a i).trans Nat.succ_lt_succ_iff.symm)
  | ap f t l u =>
    refine ⟨l h.1 a,u h.2.1 a,?_⟩
    intro i eq out
    cases f with
    | ap | lam => contradiction
    | v j =>
      have ext : d ≤ j := by
        rw [← v.inj eq] at out
        exact Nat.le_of_not_gt fun z => (Nat.not_lt_of_ge out) ((a j).mp z)
      obtain ⟨k,b,o⟩ := h.2.2 j rfl ext
      exact ⟨_,(a k).mp b,occRen r o⟩

/-- Pick any extension of the finite table. Consistency makes the choice
of edge for a repeated key irrelevant. -/
theorem extensionTable {es c} (h : Consistent es c) :
    ∃ f : Nat → T → Nat, ∀ e ∈ es, f (c e.src) (ren c e.arg) = c e.dst := by
  classical
  let key (i : Nat) (t : T) (e : Edge) := e ∈ es ∧ c e.src = i ∧ ren c e.arg = t
  let f (i : Nat) (t : T) := if g : ∃ e, key i t e then c (Classical.choose g).dst else 0
  refine ⟨f,?_⟩
  intro e he
  have g : ∃ x, key (c e.src) (ren c e.arg) x := ⟨e,he,rfl,rfl⟩
  unfold f
  rw [dif_pos g]
  obtain ⟨hx,hi,ht⟩ := Classical.choose_spec g
  exact h _ hx e he hi ht

def Fits (n : Nat) (c : Nat → Nat) (e : Edge) :=
  c e.src < n ∧ c e.dst < n ∧ Scope n (ren c e.arg) ∧ depth (ren c e.arg) ≤ n

theorem capacity (es : List Edge) (c : Nat → Nat) :
    ∃ b, ∀ n, b ≤ n → ∀ e ∈ es, Fits n c e := by
  induction es with
  | nil => exact ⟨0,by simp⟩
  | cons e es ih =>
    obtain ⟨b,z⟩ := ih
    obtain ⟨k,hk⟩ := finiteScope (ren c e.arg)
    refine ⟨b + k + c e.src + c e.dst + depth (ren c e.arg) + 1,?_⟩
    intro n hn f hf
    rcases List.mem_cons.mp hf with rfl | rest
    · exact ⟨by omega,by omega,widen hk (by omega),by omega⟩
    · exact z n (by omega) f rest

/-- A consistent colouring can be realized on any prescribed finite range.
The existential bound is used in the proof only, never by the checker. -/
theorem model {es c} (ok : Good es) (h : Consistent es c) (l : Nat) :
    ∃ s : Env, Holds es s ∧ (∀ i, i < l → Closed (s i)) ∧
      ∀ i j, i < l → j < l → (s i ≈β s j ↔ c i = c j) := by
  obtain ⟨f,edge⟩ := extensionTable h
  obtain ⟨b,all⟩ := capacity es c
  obtain ⟨k,bound⟩ := finiteBound l c
  let n := b+k+1
  obtain ⟨s,cl,inj,run⟩ := Machine.realize n f
  have low (i) (hi : i < l) : c i < n := Nat.lt_of_le_of_lt (bound i hi) (by unfold n; omega)
  refine ⟨fun i => s (c i),?_,fun i hi => cl _ (low i hi),?_⟩
  · intro e he
    obtain ⟨src,dst,sc,dp⟩ := all n (by unfold n; omega) e he
    obtain ⟨nf,ef,sh⟩ := ok e he
    have pat : Pattern n 0 (ren c e.arg) :=
      ⟨by simpa using sc,renNormal nf _,freeRen ef _,shapeRen sh (by simp)⟩
    have y := run _ src _ pat dp (by rw [edge e he]; exact dst)
    rw [edge e he,subRen] at y
    exact y
  · intro i j hi hj
    change s (c i) ≈β s (c j) ↔ _
    exact ⟨inj _ _ (low i hi) (low j hj),fun eq => by rw [eq]; exact .refl _⟩

end FrontierResearch.Graph
