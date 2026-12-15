import FrontierResearch.SimpleGeneral.Replay
import FrontierResearch.SimpleGeneral.Support

/-! Equality is preserved on the first copies of marked displays. Recurse
only on the left display. The display on the right is unrestricted. -/
namespace FrontierResearch.SimpleGeneral
open T Trace Rows Plotkin Hierarchy
local infixl:72 " ⬝ " => T.ap

open Hierarchy.Quotient (rigidTag)

variable {d : Reader} {i : Nat} {p q r s t u x y : T}

def Carries (d : Reader) (i : Nat) (p q : T) :=
  ∀ {r s}, Mark d i r s → p ≈β r → q ≈β s

theorem Mark.noBare (a : Mark d i p q) : ¬ p ≈β v i :=
  fun e => (a.eqVar e).2.2 rfl

theorem Mark.atName (a : Mark d i p q) (e : p ≈β v i ⬝ t) :
    (q = v (i+1) ∧ t ≈β ident) ∨
      ∃ r s, q = v i ⬝ s ∧ Mark d i r s ∧ Head r ∧ t ≈β r := by
  cases a with
  | name => exact (Reuse.appVar (rigidVar _) e.symm).elim
  | signal => exact .inl ⟨rfl,(cancel (rigidVar _) (rigidVar _) e.symm).2⟩
  | use m h => exact .inr ⟨_,_,rfl,m,h,(cancel (rigidVar _) (rigidVar _) e.symm).2⟩
  | abs => exact (rigidApp (rigidVar _) _ _ e.symm).elim
  | app m h _ => exact (m.noBare (cancel (m.rigid h) (rigidVar _) e).1).elim
  | @node _ q _ k _ p _ t _ =>
    obtain ⟨_,g⟩ := d.tagAt q k p t
    exact (Reuse.appVar rigidLoop (cancel (rigidTag _) (rigidVar _) (g.symm.trans e)).1).elim

theorem Mark.atApp (a : Mark d i p q) (m : Mark d i r s) (h : Head r)
    (e : p ≈β r ⬝ t) :
    ∃ f g x y, q = g ⬝ y ∧ Mark d i f g ∧ Mark d i x y ∧ r ≈β f ∧ t ≈β x := by
  cases a with
  | name => exact (Reuse.appVar (m.rigid h) e.symm).elim
  | signal | use => exact (m.noBare (cancel (m.rigid h) (rigidVar _) e.symm).1).elim
  | abs => exact (rigidApp (m.rigid h) _ _ e.symm).elim
  | app f l x => exact ⟨_,_,_,_,rfl,f,x,cancel (m.rigid h) (f.rigid l) e.symm⟩
  | @node _ q _ k _ p _ t _ =>
    obtain ⟨_,g⟩ := d.tagAt q k p t
    exact (m.noTag 0 (cancel (m.rigid h) (rigidTag _) (e.symm.trans g)).1).elim

theorem Mark.atNode {k} (a : Mark d i p q) (e : p ≈β call d.x r k x t) :
    ∃ r' s' k' l' x' y' t' u', p = call d.x r' k' x' t' ∧ q = call d.x s' l' y' u' ∧
      Mark d i r' s' ∧ Mark d i k' l' ∧ Mark d i x' y' ∧ Mark d i t' u' := by
  obtain ⟨_,g⟩ := d.tagAt r k x t
  have l := e.trans g
  cases a with
  | name => exact (Reuse.appVar (rigidTag _) l.symm).elim
  | signal | use =>
    exact (Reuse.appVar rigidLoop (cancel (rigidTag _) (rigidVar _) l.symm).1).elim
  | abs => exact (rigidApp (rigidTag _) _ _ l.symm).elim
  | app m h _ => exact (m.noTag 0 (cancel (m.rigid h) (rigidTag _) l).1).elim
  | node f a b c => exact ⟨_,_,_,_,_,_,_,_,rfl,rfl,f,a,b,c⟩

theorem Mark.allows (a : Mark d i p q) (b : Mark d i r s)
    (h : Carries d i t u) (g : Allows d.h p r t) : Allows d.h q s u := by
  by_cases f : Head p
  · rcases g with l | l | ⟨m,e⟩
    · exact (a.rigid f _ l).elim
    · exact .inr (.inl (a.ground l))
    obtain ⟨c,_,_,j,left,right⟩ := b.checks a f m
    exact .inr (.inr ⟨c,right.trans (h j (e.symm.trans left)).symm⟩)
  · obtain ⟨_,rfl⟩ : ∃ z, p = lam z :=
      Classical.byContradiction fun n => f (fun z e => n ⟨z,e⟩)
    obtain ⟨_,_,_,rfl,_⟩ := a.eqLam (.refl _)
    exact .inl (etaLam _).symm

theorem Mark.cross (a : Mark d i p q) (b : Mark d i r s)
    (h : Merge.Across ident (lam ident) p r) : Merge.Across ident (lam ident) q s := by
  rcases h with ⟨f,g⟩ | ⟨f,g⟩
  · rw [(a.eqI f).2,(b.eqL g).2]
    exact .inl ⟨.refl _,.refl _⟩
  · rw [(a.eqL f).2,(b.eqI g).2]
    exact .inr ⟨.refl _,.refl _⟩

/-- At a node use the induction hypothesis for its third field
against the whole new comparison. That other term can be larger. -/
theorem Mark.transfer (a : Mark d i p q) : Carries d i p q := by
  induction a with
  | name =>
    intro _ _ m e
    rw [(m.eqVar e.symm).2.1]
    exact .refl _
  | signal =>
    intro _ _ m e
    rcases m.atName e.symm with ⟨rfl,_⟩ | ⟨_,_,_,f,h,g⟩
    · exact .refl _
    · exact (f.rigid h _ g.symm).elim
  | use a l ih =>
    intro _ _ m e
    rcases m.atName e.symm with ⟨_,g⟩ | ⟨_,_,rfl,f,_,g⟩
    · exact (a.rigid l _ g).elim
    · exact (Conv.refl _).app (ih f g)
  | abs _ ih =>
    intro _ _ m e
    obtain ⟨_,_,_,rfl,h,g⟩ := m.eqLam e.symm
    exact (ih h g.symm).abs
  | app f l _ left right =>
    intro _ _ m e
    obtain ⟨_,_,_,_,rfl,g,v,h,j⟩ := m.atApp f l e.symm
    exact (left g h).app (right v j)
  | node a b _ t left mid third last =>
    intro _ _ m e
    obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,f,g,h,j⟩ := m.atNode e.symm
    obtain ⟨l,r,w,z⟩ := d.compare e
    refine Conv.trans ?_ (callCongr (left f l) (mid g r) (third h w) (.refl _))
    apply (d.last ..).mpr
    rcases z with v | ⟨c,u⟩
    · exact .inl (last j v)
    · exact .inr ⟨a.allows b third c,t.cross j u⟩

theorem Shows.transfer (a : Shows d i p q) (b : Shows d i r s) (h : p ≈β r) :
    q ≈β s := by
  obtain ⟨_,_,m,j,k⟩ := a
  obtain ⟨_,_,l,u,w⟩ := b
  exact k.trans ((m.transfer l (j.symm.trans (h.trans u))).trans w.symm)

/-- Every reader passes the unrestricted Simple test of C080. -/
theorem Reader.simple (d : Reader) : Contexts.Simple d.x :=
  fun _ _ t u => (d.context t).transfer (d.context u)

end FrontierResearch.SimpleGeneral
