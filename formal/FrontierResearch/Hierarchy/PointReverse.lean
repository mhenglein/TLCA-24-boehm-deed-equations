import FrontierResearch.Hierarchy.PointPlayback

/-! A successful node comparison invokes either a smaller comparison
or the open law with the hidden argument recovered in the proof. -/
namespace FrontierResearch.Hierarchy.Rotation
open T Rows Candidate
open Hierarchy.Quotient (notLoopApp notAtom rigidTag)
local infixl:72 " ⬝ " => T.ap

variable {a p q t u x y z w : T} {σ : Env} {n m i j k l : Nat}

theorem atArgument (law : Law a) (e : ∃ t, x ≈β a ⬝ t ⬝ ident) :
    a ⬝ x ⬝ ident ≈β a ⬝ x ⬝ lam ident := by
  obtain ⟨b,h⟩ := e
  have j := (Conv.refl a).app h
  exact (j.app (.refl _)).trans ((law b).trans (j.symm.app (.refl _)))

theorem nodes (law : Law a)
    (b : Display a i p x) (c : Display a j t z) (d : Display a k q y) (h : Display a l u w)
    (g : Tagged 1 σ) (f : Below a (i+j+3) σ)
    (e : sub σ (node p t) ≈β sub σ (node q u)) : a ⬝ x ⬝ z ≈β a ⬝ y ⬝ w := by
  rw [subNode,subNode] at e
  have r := firstField e
  have eq := (Conv.refl a).app (f (by omega) b d r)
  apply Conv.trans _ (eq.app (.refl w))
  rcases (response ..).mp (e.trans (nodeCongr r.symm (.refl _))) with same|⟨ok,cross⟩
  · exact (Conv.refl _).app (f (by omega) c h same)
  have granted := atArgument law (fromReturn b g f (by omega) ok)
  rcases cross with ⟨left,right⟩|⟨left,right⟩
  · have j := f (by omega) c idView left
    have k := f (by omega) constView h right.symm
    exact ((Conv.refl _).app j).trans (granted.trans ((Conv.refl _).app k))
  · have j := f (by omega) c constView left
    have k := f (by omega) idView h right.symm
    exact ((Conv.refl _).app j).trans (granted.symm.trans ((Conv.refl _).app k))

theorem displayReflect (law : Law a) (g : Tagged 1 σ) (b : Display a n p x)
    (c : Display a m q y) (e : sub σ p ≈β sub σ q) : x ≈β y := by
  induction n using Nat.strongRecOn generalizing p q x y m σ with
  | ind n ih =>
    have f {τ} (u : Tagged 1 τ) : Below a n τ := fun {_ _ _ _ _ _} k => ih _ k u
    cases b with
    | name i =>
      cases c with
      | name j =>
        obtain ⟨_,_,_,l,r⟩ := e
        rw [g.2 ((frozenVar g l).symm.trans (frozenVar g r))]
        exact .refl _
      | abs => exact (hardVar i g _ e).elim
      | node =>
        rw [subNode] at e
        exact (notAtom g (rigidTag _) (notLoopApp rigidLoop) ((exposeNode ..).symm.trans e.symm)).elim
      | app h v _ => exact (notAtom g (v.rigid h g) (v.noLoop g) e.symm).elim
    | abs b =>
      cases c with
      | name i => exact (hardVar i g _ e.symm).elim
      | abs c => exact (f g.lift (by omega) b c ((wrap_iff 1 _ _).mp e)).abs
      | app h v _ => exact (rigidApp (v.rigid h g) _ _ e.symm).elim
      | node =>
        rw [subNode] at e
        exact (sealedRigid _ _ _ e.symm).elim
    | app h v w =>
      have r := v.rigid h g
      cases c with
      | name => exact (notAtom g r (v.noLoop g) e).elim
      | abs => exact (rigidApp r _ _ e).elim
      | node =>
        rw [subNode] at e
        exact (v.noTag g (cancel r (rigidTag _) (e.trans (exposeNode ..))).1).elim
      | app l x y =>
        obtain ⟨j,k⟩ := cancel r (x.rigid l g) e
        exact (f g (by omega) v x j).app (f g (by omega) w y k)
    | node u v =>
      cases c with
      | name =>
        rw [subNode] at e
        exact (notAtom g (rigidTag _) (notLoopApp rigidLoop) ((exposeNode ..).symm.trans e)).elim
      | abs =>
        rw [subNode] at e
        exact (sealedRigid _ _ _ e).elim
      | app h b _ =>
        rw [subNode] at e
        exact (b.noTag g (cancel (b.rigid h g) (rigidTag _) (e.symm.trans (exposeNode ..))).1).elim
      | node w z => exact nodes law u v w z g (f g) e

end FrontierResearch.Hierarchy.Rotation
