import FrontierResearch.Hierarchy.PointDisplay

/-! A guard admits an actual application in the comparison only
when the operator is rigid. Descent needs a rank on one side. -/
namespace FrontierResearch.Hierarchy.Diagonal
open T Plotkin Rows Candidate Merge
open FrontierResearch.Hierarchy.Quotient (notLoopApp notAtom rigidTag)
local infixl:72 " ⬝ " => T.ap

def Below (n : Nat) (σ : Env) := ∀ {i j p q}, i < n → Display i p → Display j q →
    sub σ p ≈β sub σ q → p ≈β q

variable {p q r t x y z u : T} {σ : Env} {n m i j k l : Nat}

theorem fromTest (a : Display i p) (b : Display j q) (c : Display k r)
    (g : Tagged 1 σ) (f : Below (i+j+k+l+3) σ)
    (h : AllowedAt (sub σ p) (sub σ q) (sub σ r)) : AllowedAt p q r := by
  by_cases e : ∃ d, p = lam d
  · obtain ⟨_,rfl⟩ := e
    exact .inl (etaLam _).symm
  · have s : Head p := fun d h => e ⟨d,h⟩
    exact .inr (f (by omega) (.app s a b) c (h.resolve_left (a.rigid s g _)))

theorem nodes (a : Display i p) (b : Display j q) (c : Display k r) (d : Display l t)
    {i' j' k' l'} (w : Display i' x) (v : Display j' y) (s : Display k' z) (o : Display l' u)
    (g : Tagged 1 σ) (f : Below (i+j+k+l+3) σ)
    (e : sub σ (token p q r t) ≈β sub σ (token x y z u)) :
    token p q r t ≈β token x y z u := by
  rw [subToken,subToken] at e
  obtain ⟨h,j,k⟩ := tokenParams e
  have h' := f (by omega) a w h
  have j' := f (by omega) b v j
  have k' := f (by omega) c s k
  apply Conv.trans _ (tokenCongr h' j' k' (.refl u))
  apply (response ..).mpr
  have e' := e.trans (tokenCongr h.symm j.symm k.symm (.refl _))
  rcases (response ..).mp e' with y|⟨yes,cross⟩
  · exact .inl (f (by omega) d o y)
  · refine .inr ⟨fromTest a b c g f yes,?_⟩
    have idc : Display 1 ident := .abs (.name _)
    have lc : Display 2 (lam ident) := .abs idc
    rcases cross with ⟨left,right⟩|⟨left,right⟩
    · exact .inl ⟨f (by omega) d idc left,(f (by omega) lc o right.symm).symm⟩
    · exact .inr ⟨f (by omega) d lc left,(f (by omega) idc o right.symm).symm⟩

theorem displayReflect (g : Tagged 1 σ) (a : Display n p) (b : Display m q)
    (e : sub σ p ≈β sub σ q) : p ≈β q := by
  induction n using Nat.strongRecOn generalizing p q m σ with
  | ind n ih =>
    have f {τ} (u : Tagged 1 τ) : Below n τ := fun {_ _ _ _} k => ih _ k u
    cases a with
    | name i =>
      cases b with
      | name j =>
        obtain ⟨_,_,_,l,r⟩ := e
        rw [g.2 ((frozenVar g l).symm.trans (frozenVar g r))]
        exact .refl _
      | abs => exact (hardVar i g _ e).elim
      | node =>
        rw [subToken] at e
        exact (notAtom g (rigidTag _) (notLoopApp rigidLoop) e.symm).elim
      | app h v _ => exact (notAtom g (v.rigid h g) (v.noLoop g) e.symm).elim
    | abs a =>
      cases b with
      | name i => exact (hardVar i g _ e.symm).elim
      | abs b => exact (f g.lift (by omega) a b ((wrap_iff 1 _ _).mp e)).abs
      | app h v _ => exact (rigidApp (v.rigid h g) _ _ e.symm).elim
      | node =>
        rw [subToken] at e
        exact (rigidApp (rigidTag _) _ _ e.symm).elim
    | app h v w =>
      have r := v.rigid h g
      cases b with
      | name => exact (notAtom g r (v.noLoop g) e).elim
      | abs => exact (rigidApp r _ _ e).elim
      | node =>
        rw [subToken] at e
        exact (v.noTag g (cancel r (rigidTag _) e).1).elim
      | app l x y =>
        obtain ⟨j,k⟩ := cancel r (x.rigid l g) e
        exact (f g (by omega) v x j).app (f g (by omega) w y k)
    | node a b₁ c d =>
      cases b with
      | name =>
        rw [subToken] at e
        exact (notAtom g (rigidTag _) (notLoopApp rigidLoop) e).elim
      | abs =>
        rw [subToken] at e
        exact (rigidApp (rigidTag _) _ _ e).elim
      | app h v _ =>
        rw [subToken] at e
        exact (v.noTag g (cancel (v.rigid h g) (rigidTag _) e.symm).1).elim
      | node w v s o => exact nodes a b₁ c d w v s o g (f g) e

end FrontierResearch.Hierarchy.Diagonal
