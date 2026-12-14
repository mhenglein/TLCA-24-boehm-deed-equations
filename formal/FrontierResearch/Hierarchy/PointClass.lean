import FrontierResearch.Hierarchy.PointClean
import FrontierResearch.Hierarchy.PointRestore
import FrontierResearch.Hierarchy.PointProjection

/-! Each of the protected grammars excludes x x at a general name x.
The lemmas concern concrete syntax, regardless of the value read. -/
namespace FrontierResearch.Hierarchy.Diagonal
open T Budget OpenLaw Merge Slide
local infixl:72 " ⬝ " => T.ap

variable {c : OpenLaw.Model} {m : Slide.Model} {d n : Nat} {k : Bool}
    {i : Option Bool} {e : Ctx} {p x : T} {l : Stack}

theorem viewNe (h : View c e d true p x) (g : e n = false) : p ≠ v n := by
  rintro rfl
  cases h with
  | name a => exact Bool.noConfusion (g.symm.trans (a rfl))

theorem viewClear (h : View c e d k p x) (g : e n = false) : Clear n p := by
  have idc {n} : Clear n ident := closed (by simp [Closed,ident])
  induction h generalizing n with
  | name => trivial
  | atom i => exact closed (tagClosed (2+i))
  | abs _ ih => exact ih (n:=n+1) g
  | @app _ _ _ j _ _ _ _ _ a b left right =>
    cases j with
    | true => exact (left g).app (right g) (viewNe a g)
    | false => exact (left g).arg (right g) (viewNe b g)
  | main _ ih =>
    exact (((closed (show Closed (Budget.gate (job c.op) ⬝ Budget.gate (job c.op)) from
      ⟨(gateData _).1,(gateData _).1⟩)).app (ih g) (by simp)).app idc
        (by simp)).app idc (by simp)
  | wrap _ _ ih => exact (closed (tagClosed 1)).app (ih g) (by simp [tag])
  | fst _ _ _ a b f =>
    have j := (gateData progF).1
    exact ((((closed (show Closed (Budget.gate progF ⬝ Budget.gate progF) from ⟨j,j⟩)).app
      (a g) (by simp)).app (b g) (by simp)).app (f g) (by simp)).app idc (by simp)
  | snd _ a =>
    have j := (gateData progG).1
    exact ((closed (show Closed (Budget.gate progG ⬝ Budget.gate progG) from ⟨j,j⟩)).app
      (a g) (by simp)).app idc (by simp)
  | link _ _ a b =>
    exact ((closed (tagClosed 0)).app (a g) (by simp [tag])).app (b g) (by simp)

theorem readNe (h : Read m e d (some true) p x l) (g : e n = false) : p ≠ v n := by
  rintro rfl
  cases h with
  | name a => exact Bool.noConfusion (g.symm.trans (a rfl))

theorem command {u z j} (a : Clear n u) (b : Clear n z) (r : j < 4) :
    Clear n (cmd (key m.code) j u z) := by
  have h : Closed (key m.code) := (gateData _).1
  have v := closed (n:=n) (show Closed (key m.code ⬝ key m.code ⬝ markers 4 j) from
    ⟨⟨h,h⟩,selectorClosed r⟩)
  exact ((v.app a (by simp)).app b (by simp)).app
    (closed (by simp [Closed,ident])) (by simp)

theorem readClear (h : Read m e d i p x l) (g : e n = false) : Clear n p := by
  induction h generalizing n with
  | name => trivial
  | atom i => exact closed (tagClosed (1+i))
  | abs _ ih => exact ih (n:=n+1) g
  | @app _ _ _ j _ _ _ _ _ a b left right =>
    cases j with
    | true => exact (left g).app (right g) (readNe a g)
    | false => exact (left g).arg (right g) (readNe b g)
  | pay a _ _ f b => exact (f g).app (b g) (readNe a g)
  | front _ _ _ f b => exact command (f g) (b g) (by decide)
  | rear _ f => exact command (f g) (closed (by simp [Closed,ident])) (by decide)
  | slot _ _ f b =>
    exact ((closed (tagClosed 0)).app (f g) (by simp [tag])).app (b g) (by simp)

end FrontierResearch.Hierarchy.Diagonal
