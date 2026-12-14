import FrontierResearch.Hierarchy.PointShade

/-! A common restored tree has a unique label up to pointwise β.
There is no requirement that conversion between two arbitrary Q
commands be injective. -/
namespace FrontierResearch.Hierarchy.Binary
open T Budget Program Realizers Rows Trace
local infixl:72 " ⬝ " => T.ap

variable {c : Controller} {n : Nat} {l r a b : T} {u v : Data}

theorem cancelShift {g} (e : ∀ h, transpose u g h ≈β transpose v g h) (h) :
    u h ≈β v h := by
  simpa only [transpose,twice] using e (add h g)

theorem Shade.unique {t} (s : Shade c n l r u t) (q : Shade c n a b v t) :
    l ≈β a ∧ r ≈β b ∧ ∀ h, u h ≈β v h := by
  induction s generalizing v with
  | @leaf m x y f u _ p j k =>
    generalize e : Y c m x y f = t at q
    cases q with
    | @leaf i d z h _ _ w p' q' =>
      simp only [Y,state,frame,ap.injEq] at e
      have z' := numInj e.1.1.1.1.2
      subst i
      obtain ⟨⟨⟨⟨_,rfl⟩,rfl⟩,e⟩,_⟩ := e
      refine ⟨p.symm.trans w,j.symm.trans p',fun g => ?_⟩
      have d := k g
      rw [vecInj e _ (clipBelow m g)] at d
      exact d.symm.trans (q' g)
    | fork | top => cases e
  | @fork m f u k ih =>
    generalize e : Q c m f = t at q
    cases q with
    | @fork i g _ w =>
      simp only [Q,box,frame,ap.injEq] at e
      have h := numInj e.1.1.1.1.2
      subst i
      have d := w _ (zeroBelow _)
      rw [← vecInj e.1.2 _ (zeroBelow m)] at d
      obtain ⟨x,y,p⟩ := ih _ (zeroBelow m) d
      exact ⟨x,y,cancelShift p⟩
    | leaf | top => cases e
  | top _ ih =>
    cases q with
    | top j =>
      obtain ⟨x,y,p⟩ := ih j
      exact ⟨x,y,cancelShift p⟩

theorem frameStep {w k m d v z t}
    (e : Step w (frame (start (source c)) k m d v z) t) :
    ∃ x y p, Step w d x ∧ Step w v y ∧ Step w z p ∧
      (t = frame (start (source c)) k m x y p ∨ (w = true ∧ Path 0 t (live c k m x y p))) := by
  cases e with
  | app q j =>
    rw [still (p:=ident) trivial j.par]
    cases q with
    | app q a =>
      cases q with
      | app q b =>
        cases q with
        | app q d =>
          cases q with
          | app q i =>
            rw [still (numNormal _) i.par]
            cases q with
            | app q r =>
              rw [still (numNormal _) r.par]
              refine ⟨_,_,_,d,b,a,?_⟩
              rcases opened q with rfl|⟨rfl,p⟩
              · exact .inl rfl
              · exact .inr ⟨rfl,((((((p.app _).app _).app _).app _).app _).app _)⟩

end FrontierResearch.Hierarchy.Binary
