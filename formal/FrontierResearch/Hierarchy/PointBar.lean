import FrontierResearch.Hierarchy.PointClass

/-! Every concrete small reader in either grammar satisfies the
diagonal implication with a bare variable in the conclusion. -/
namespace FrontierResearch.Hierarchy.Diagonal
open T Budget OpenLaw Slide
local infixl:72 " ⬝ " => T.ap

def lhs (a p r t : T) := a ⬝ ident ⬝ p ⬝ p ⬝ r ⬝ t
def Test (a p r : T) := lhs a p r ident ≈β lhs a p r (lam ident)
def Rule (a : T) := Test a (v 0) (v 0 ⬝ v 0) → ∀ p r, Test a p r
def ctx : Ctx := fun _ => false

variable {c : OpenLaw.Model} {m : Slide.Model} {a x p q r t : T}

theorem testCongr {b u} (h : a ≈β b) (i : p ≈β q) (j : r ≈β u) :
    Test a p r ↔ Test b q u := by
  have g := ((((h.app (.refl ident)).app i).app i).app j)
  exact ⟨fun f => (g.app (.refl ident)).symm.trans (f.trans (g.app (.refl (lam ident)))),
    fun f => (g.app (.refl ident)).trans (f.trans (g.app (.refl (lam ident))).symm)⟩

theorem Rule.congr {b} (j : Rule a) (h : a ≈β b) : Rule b :=
  fun k p r => (testCongr h (.refl p) (.refl r)).mp
    (j ((testCongr h (.refl _) (.refl _)).mpr k) p r)

theorem byRestore {P : T → Prop} (ca : Closed a) (i : Completes P) (j : Kept P)
    (f : ∀ t, P t → Clear 0 t)
    (l : P (lhs a (v 0) (v 1) ident)) (r : P (lhs a (v 0) (v 1) (lam ident))) :
    Rule a := by
  intro h p u
  have z := reflect i j f l r (by simp only [lhs,sub,fixed ca]; exact h)
  have k := z.inst (push p (one u))
  simp only [lhs,sub,fixed ca] at k
  exact k

theorem viewRule (ca : Closed a) (h : Realizes c c.op) (v : View c ctx 0 true a x) :
    Rule a := by
  let P (t) := ∃ y, View c ctx 0 false t y
  have idv : View c ctx 0 false ident ident := .abs (.name (by simp [Le]))
  have base := (((v.smallApp idv).smallApp
    (View.name (k:=false) (i:=0) (by simp [Le]))).smallApp
    (View.name (k:=false) (i:=0) (by simp [Le]))).smallApp
    (View.name (k:=false) (i:=1) (by simp [Le]))
  have lv : View c ctx 0 false (lam ident) (lam ident) := .abs (.abs (.name (by simp [Le])))
  refine byRestore (P:=P) ca ?_ ?_ (fun _ t => viewClear t.choose_spec rfl)
    ⟨_,(base.smallApp idv).gen⟩ ⟨_,(base.smallApp lv).gen⟩
  · rintro _ _ ⟨_,a⟩ g
    obtain ⟨_,_,r,_,u,_⟩ := a.restore h (Budget.unrestricted g)
    exact ⟨_,r,_,u⟩
  · rintro _ _ ⟨_,a⟩ g
    obtain ⟨_,_,_,e,u,_⟩ := a.restore h g
    exact ⟨_,(e rfl).symm ▸ u⟩

theorem readRule (ca : Closed a) (h : Valid m) (v : Read m ctx 0 (some true) a x []) :
    Rule a := by
  let P (t) := ∃ y, Read m ctx 0 (some false) t y []
  have idv : Read m ctx 0 (some false) ident ident [] := .abs (.name (by simp [Le]))
  have base := (((v.sapp idv).sapp
    (Read.name (k:=false) (i:=0) (by simp [Le]))).sapp
    (Read.name (k:=false) (i:=0) (by simp [Le]))).sapp
    (Read.name (k:=false) (i:=1) (by simp [Le]))
  have lv : Read m ctx 0 (some false) (lam ident) (lam ident) [] :=
    .abs (.abs (.name (by simp [Le])))
  refine byRestore (P:=P) ca ?_ ?_ (fun _ t => readClear t.choose_spec rfl)
    ⟨_,(base.sapp idv).gen⟩ ⟨_,(base.sapp lv).gen⟩
  · rintro _ _ ⟨_,a⟩ g
    obtain ⟨_,_,r,_,u,_⟩ := a.restore h (Budget.unrestricted g)
    exact ⟨_,r,_,u⟩
  · rintro _ _ ⟨_,a⟩ g
    obtain ⟨_,_,_,e,u,_⟩ := a.restore h g
    exact ⟨_,(e rfl).symm ▸ u⟩

end FrontierResearch.Hierarchy.Diagonal
