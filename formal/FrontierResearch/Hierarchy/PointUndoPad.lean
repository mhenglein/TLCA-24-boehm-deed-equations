import FrontierResearch.Hierarchy.PointSpinePack

/-! At a full result no inserted binder can survive. This
reflects an equality to such a result through widening, without
contracting eta in the equality being tested. -/
namespace FrontierResearch.Hierarchy.Saturation
open T Trace ContextTest
local infixl:72 " ⬝ " => T.ap

variable {d n m k i : Nat} {p q a b r s : T}

theorem Full.length (h : Full d n p) (e : AtHead n k p) : d ≤ k := by
  induction h generalizing k with
  | name j => cases e; exact (j rfl).elim
  | abs => cases e
  | entire => exact Nat.le_of_eq ((copyHead ..).count e)
  | app _ _ l _ =>
    cases e with
    | next u => exact Nat.le.step (l u)

theorem Full.noLast (h : Full d n (p ⬝ v i)) (e : AtHead n k p) (g : k < d) :
    False := by
  generalize u : p ⬝ v i = t at h
  cases h with
  | name | abs => cases u
  | app h _ =>
    cases u
    exact Nat.not_le_of_lt g (h.length e)
  | entire =>
    cases d with
    | zero => cases u
    | succ => cases u

theorem Insert.noSpare (h : Insert d n p q) (g : Accept d n q) : p = q := by
  induction h with
  | name => rfl
  | app _ _ l r => rw [l g.parts.1,r g.parts.2]
  | abs _ ih => exact congrArg lam (ih (.inl g.body))
  | pad e w _ ih =>
    have j := g.body
    rw [← ih (.inl j)] at j
    exact (j.noLast (e.rename Nat.succ) w).elim

theorem Insert.reflect (h : Insert d n p q) (e : Hits (region d) n q) : p ≈β q := by
  obtain ⟨_,⟨_,_,_,u,w⟩,a⟩ := e
  obtain ⟨_,l,g⟩ := h.run u
  have j := g.noSpare (Region.run a w)
  rw [j] at l
  exact l.conv.trans u.conv.symm

theorem subWide (σ d p) : sub σ (wide d p) = wide d (sub σ p) := by
  induction d generalizing p σ with
  | zero => rfl
  | succ d ih => simp only [wide,sub,ih,throughWk,ext]

theorem renWide (f d p) : ren f (wide d p) = wide d (ren f p) := by
  induction d generalizing p f with
  | zero => rfl
  | succ d ih => simp only [wide,ren,ih,wk,renRen,up]

theorem extWiden (d n) : ext (widen d n) = widen d (n+1) := by
  simp only [widen,Interpolate.putExt,wk,renWide,ren]

theorem copyNext (d p) : copies (d+1) p = copies d (p ⬝ ident) := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg (· ⬝ ident) ih

theorem copyCongr (e : p ≈β q) (d) : copies d p ≈β copies d q := by
  induction d with
  | zero => exact e
  | succ d ih => exact ih.app (.refl _)

theorem undoWide (d p) : copies d (wide d p) ≈β copies d p := by
  induction d generalizing p with
  | zero => exact .refl _
  | succ d ih =>
    rw [copyNext,copyNext,wide]
    have e := (Par.beta (idle (wide d (wk p ⬝ v 0))) (idle ident)).conv
    rw [subWide,sub,dropWk,sub,one] at e
    exact (copyCongr e d).trans (ih _)

theorem Full.undo (h : Full d n p) : sub (widen d n) p ≈β p := by
  induction h with
  | name j => simp only [sub,widen,Interpolate.put,if_neg j]; exact .refl _
  | app _ _ l r => exact l.app r
  | abs _ ih => rw [sub,extWiden]; exact ih.abs
  | entire =>
    simp only [copySub,sub,widen,Interpolate.put,↓reduceIte]
    exact undoWide ..

theorem forced (h : ∃ t, p ≈β t ∧ Full d n t)
    (j : sub (widen d n) p ≈β sub (widen d n) q) : p ≈β q := by
  obtain ⟨t,u,g⟩ := h
  have w := (u.inst (widen d n)).trans g.undo
  have e := j.symm.trans w
  exact (u.trans w.symm).trans (j.trans
    ((Insert.all d n q).reflect ⟨t,e,.inl g⟩).symm)

end FrontierResearch.Hierarchy.Saturation
