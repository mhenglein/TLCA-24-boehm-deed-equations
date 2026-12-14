import FrontierResearch.Hierarchy.PointLift

/-! Erasure after any number of one-step expansions at free
variable occurrences lifts back to erasure before expansion.
Marks can be duplicated or removed independently. -/
namespace FrontierResearch.Hierarchy.Expansion
open T Rows Trace Plotkin Layer
local infixl:72 " ⬝ " => T.ap

inductive Mark : Nat → T → T → Prop where
  | name {n i} : Mark n (v i) (v i)
  | abs {n p q} : Mark (n+1) p q → Mark n (lam p) (lam q)
  | app {n p q r s} : Mark n p q → Mark n r s → Mark n (p ⬝ r) (q ⬝ s)
  | etaVar {n i} : n ≤ i → Mark n (v i) (eta (v i))

variable {n m i k : Nat} {p q r t u : T}

theorem Mark.rename (h : Mark n p q) {f : Nat → Nat} (g : Higher n m f) :
    Mark m (ren f p) (ren f q) := by
  induction h generalizing m f with
  | name => exact .name
  | abs _ ih => exact .abs (ih g.more)
  | app _ _ l r => exact .app (l g) (r g)
  | @etaVar n i j =>
    change Mark m (v (f i)) (eta (v (f i)))
    obtain ⟨a,rfl⟩ : ∃ a, i = a+n := ⟨i-n,by omega⟩
    exact .etaVar (by rw [g a]; omega)

theorem Mark.subst (h : Mark n p q) {σ τ : Env}
    (a : Above n m σ) (b : Above n m τ)
    (z : ∀ i, i < n → Mark m (σ i) (τ i)) : Mark m (sub σ p) (sub τ q) := by
  induction h generalizing m σ τ with
  | @name n i =>
    by_cases l : i < n
    · exact z i l
    obtain ⟨j,rfl⟩ : ∃ j, i = j+n := ⟨i-n,by omega⟩
    rw [sub,sub,a j,b j]
    exact .name
  | abs _ ih =>
    apply Mark.abs
    apply ih a.more b.more
    intro i j
    cases i with
    | zero => exact .name
    | succ i => exact (z i (by omega)).rename (higherSucc _)
  | app _ _ l r => exact .app (l a b z) (r a b z)
  | @etaVar n i e =>
    obtain ⟨j,rfl⟩ : ∃ j, i = j+n := ⟨i-n,by omega⟩
    rw [sub,subEta,sub,a j,b j]
    exact .etaVar (by omega)

theorem Mark.beta {s} (h : Mark (n+1) p q) (a : Mark n r s) :
    Mark n (sub (one r) p) (sub (one s) q) := by
  apply h.subst (aboveOne _ _) (aboveOne _ _)
  intro i l
  cases i with
  | zero => exact a
  | succ => exact .name

theorem Mark.step (h : Mark n p q) (e : Par q r) : ∃ s, Par p s ∧ Mark n s r := by
  induction h generalizing r with
  | name => cases e; exact ⟨_,.var _,.name⟩
  | abs _ ih =>
    cases e with
    | abs j =>
      obtain ⟨_,g,k⟩ := ih j
      exact ⟨_,.abs g,.abs k⟩
  | app hx _ l r =>
    cases e with
    | app x y =>
      obtain ⟨_,f,g⟩ := l x
      obtain ⟨_,h,k⟩ := r y
      exact ⟨_,.app f h,.app g k⟩
    | beta x y =>
      obtain ⟨_,h,k⟩ := r y
      cases hx with
      | abs _ =>
        obtain ⟨_,f,g⟩ := l (.abs x)
        cases f with
        | abs f =>
          cases g with
          | abs g => exact ⟨_,.beta f h,g.beta k⟩
      | etaVar =>
        rw [still (by simp [Head,wk]) x]
        exact ⟨_,.app (.var _) h,.app .name k⟩
  | etaVar a =>
    rw [still (by simp [eta,Head,wk]) e]
    exact ⟨_,.var _,.etaVar a⟩

theorem Mark.run (h : Mark n p q) (e : Run i q r) : ∃ s, Run i p s ∧ Mark n s r := by
  induction e generalizing p with
  | nil => exact ⟨_,.nil,h⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.step a
    obtain ⟨_,w,z⟩ := ih v
    exact ⟨_,.step u w,z⟩

theorem Mark.smaller (h : Mark n p q) (g : Scope k q) : Scope k p := by
  induction h generalizing k with
  | name => exact g
  | abs _ ih => exact ih g
  | app _ _ l r => exact ⟨l g.1,r g.2⟩
  | etaVar => simpa [eta,wk] using g

theorem Mark.inside {σ τ} (g : Scope k p) (a : ∀ i, i < k → Mark n (σ i) (τ i)) :
    Mark n (sub σ p) (sub τ p) := by
  induction p generalizing n k σ τ with
  | v i => exact a i g
  | ap _ _ l r => exact .app (l g.1 a) (r g.2 a)
  | lam _ ih =>
    apply Mark.abs
    apply ih g
    intro i hi
    cases i with
    | zero => exact .name
    | succ i => exact (a i (by omega)).rename (higherSucc _)

theorem Mark.same (p n) : Mark n p p := by
  induction p generalizing n with
  | v => exact .name
  | lam _ ih => exact .abs (ih _)
  | ap _ _ l r => exact .app (l _) (r _)

/-- If the marked term equals a term in a smaller scope,
the original has a reduct in that scope too. -/
theorem erase (h : Mark n p q) (e : q ≈β r) (g : Scope k r) :
    ∃ s, p ≈β s ∧ Scope k s := by
  obtain ⟨_,_,_,a,b⟩ := e
  obtain ⟨_,c,d⟩ := h.run a
  exact ⟨_,c.conv,d.smaller (Interpolate.runScope g b)⟩

end FrontierResearch.Hierarchy.Expansion
