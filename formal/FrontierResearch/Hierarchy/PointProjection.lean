import FrontierResearch.Hierarchy.PointPath

/-! Restore tapes and terms simultaneously. Zero-cost steps
already preserve readability, including for a pending application. -/
namespace FrontierResearch.Hierarchy.Slide
open T Trace Budget
open OpenLaw (Ctx)
local infixl:72 " ⬝ " => T.ap

variable {m : Model} {d : Nat} {e : Ctx} {i : Option Bool} {k j w : Bool}
  {p q x y : T} {l : Stack}

theorem Read.restore (ok : Valid m) (a : Read m e d i p x l) (b : Step w p q) :
    Back m e d i w q x l := by
  induction a generalizing q with
  | name h =>
    cases b
    exact ⟨_,_,.nil,fun _ => rfl,.name h,.refl _⟩
  | atom i =>
    rw [tagStill (k:=1+i) b.par]
    exact ⟨_,_,.nil,fun _ => rfl,.atom i,.refl _⟩
  | abs _ ih =>
    cases b with
    | abs u =>
      obtain ⟨_,_,r,g,a,s⟩ := ih u
      exact ⟨_,_,r.abs,fun h => congrArg lam (g h),.abs a,s.abs⟩
  | app h _ _ left right =>
    cases b with
    | app i j =>
      obtain ⟨_,_,p,f,a,u⟩ := left i
      obtain ⟨_,_,q,g,z,s⟩ := right j
      exact ⟨_,_,applyFree p q,fun w => congr (congrArg ap (f w)) (g w),.app h a z,u.app s⟩
    | beta _ i j => exact backBeta h (left (.abs i)) (right j)
  | pay a _ h left right =>
    cases b with
    | app i j =>
      obtain ⟨_,_,p,f,a,u⟩ := left i
      obtain ⟨_,_,q,g,z,s⟩ := right j
      exact ⟨_,_,applyFree p q,fun w => congr (congrArg ap (f w)) (g w),
        .pay a z (s.symm.trans h),u⟩
    | beta => cases a
  | front _ _ h left right =>
    cases b with
    | app g j =>
      rw [still (p:=ident) trivial j.par]
      cases g with
      | app i u =>
        cases i with
        | app t v =>
          cases t with
          | app r s =>
            rw [still ((selectors 4).nf 1 (by decide)) s.par]
            exact backFront ok h r (left v) (right u)
  | rear _ ih =>
    cases b with
    | app g j =>
      rw [still (p:=ident) trivial j.par]
      cases g with
      | app i u =>
        rw [still (p:=ident) trivial u.par]
        cases i with
        | app t v =>
          cases t with
          | app r s =>
            rw [still ((selectors 4).nf 2 (by decide)) s.par]
            exact backRear ok r (ih v)
  | slot _ _ left right =>
    cases b with
    | app g h =>
      cases g with
      | app i j =>
        rw [tagStill i.par]
        obtain ⟨_,_,p,f,a,u⟩ := left j
        obtain ⟨_,_,_,q,v,t,r⟩ := right h
        exact ⟨_,_,_,applyFree (p.arg _) q,fun w => congr (congrArg Slide.slot (f w)) (v w),
          .slot a t,r.cons u⟩

theorem Read.reflect (ok : Valid m) (a : Read m e d (some k) p x [])
    (b : Read m e d (some j) q y []) (h : p ≈β q) : x ≈β y := by
  let P (x p : T) := ∃ z, Read m e d (some false) p z [] ∧ x ≈β z
  have complete (x) : Completes (P x) := by
    rintro t u ⟨_,g,i⟩ l
    obtain ⟨_,_,p,_,j,f⟩ := g.restore ok (Budget.unrestricted l)
    exact ⟨_,p,_,j,i.trans f⟩
  have keep (x) : Kept (P x) := by
    rintro t u ⟨_,g,i⟩ l
    obtain ⟨_,_,_,r,j,f⟩ := g.restore ok l
    exact ⟨_,(r rfl).symm ▸ j,i.trans f⟩
  obtain ⟨_,⟨_,l,s⟩,⟨_,r,t⟩⟩ :=
    projectEqual (complete x) (complete y) (keep x) (keep y) ⟨_,a.gen,.refl _⟩ ⟨_,b.gen,.refl _⟩ h
  exact s.trans ((l.unique r).trans t.symm)

end FrontierResearch.Hierarchy.Slide
