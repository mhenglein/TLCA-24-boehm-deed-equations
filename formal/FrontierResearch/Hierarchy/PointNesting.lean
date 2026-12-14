import FrontierResearch.Hierarchy.PointExamine

/-! Track k (λy.P(a,k,y,k y)) after supplying k with its
two extra fields. Inserting the signal v I gives the original
application by β alone. -/
namespace FrontierResearch.Hierarchy.Nested
open T Rows Trace Plotkin Contexts
local infixl:72 " ⬝ " => T.ap

def applyP (p a k y r) := sub (quadEnv a k y r) p
def fn (p a k) := lam (applyP p (wk a) (wk k) (v 0) (wk k ⬝ v 0))
def uses (t p a k) := eval t a k (k ⬝ fn p a k)
def packet (c z r) := c ⬝ r ⬝ (r ⬝ ident) ⬝ (r ⬝ z)
def tap (c z) := lam (packet (wk c) (wk z) (v 0))
def middle (p a c z) :=
  lam (applyP p (wk a) (wk (tap c z)) (v 0) (packet (wk c) (wk z) (v 0)))
def left (p a c z) := applyP p a (tap c z) ident (c ⬝ ident ⬝ ident ⬝ z)
def right (p a c z h j) := applyP p a (tap c z) z (c ⬝ z ⬝ j ⬝ h)
def outlet (p a c z h j) :=
  c ⬝ middle p a c z ⬝ left p a c z ⬝ right p a c z h j
def display (t p a z h j c) := eval t a (tap c z) (outlet p a c z h j)

variable {n : Nat} {p t k l y w r s a b : T}

theorem applySub (g : Scope 4 p) (σ a k y r) :
    sub σ (applyP p a k y r) = applyP p (sub σ a) (sub σ k) (sub σ y) (sub σ r) := by
  rw [applyP,subSub,applyP]
  apply agree g
  apply four <;> rfl

theorem applyCongr (g : Scope 4 p) (e : a ≈β b) (f : k ≈β l) (i : y ≈β w) (j : r ≈β s) :
    applyP p a k y r ≈β applyP p b l w s := by
  apply subCongr g
  exact four j i f e

theorem fnSub (g : Scope 4 p) (σ a k) : sub σ (fn p a k) = fn p (sub σ a) (sub σ k) := by
  simp only [fn,sub,applySub g,throughWk]
  rfl

theorem usesSub (h : Scope 3 t) (g : Scope 4 p) (σ a k) :
    sub σ (uses t p a k) = uses t p (sub σ a) (sub σ k) := by
  simp only [uses,evalSub h,sub,fnSub g]

theorem tapSub (σ c z) : sub σ (tap c z) = tap (sub σ c) (sub σ z) := by
  simp only [tap,packet,sub,throughWk,fixed DeedProbe.safeI.1]
  rfl

theorem displaySub (h : Scope 3 t) (g : Scope 4 p) (σ a z u j c) :
    sub σ (display t p a z u j c) =
      display t p (sub σ a) (sub σ z) (sub σ u) (sub σ j) (sub σ c) := by
  simp only [display,outlet,left,middle,right,evalSub h,applySub g,sub,
    throughWk,tapSub,packet,fixed DeedProbe.safeI.1]
  rfl

theorem tapAt (c z r) : tap c z ⬝ r ≈β packet c z r := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [packet,sub,dropWk,fixed DeedProbe.safeI.1]
  exact .refl _

theorem etaAt (x y) : eta x ⬝ y ≈β x ⬝ y := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,dropWk]
  exact .refl _

theorem middleAt (g : Scope 4 p) (a c z y) :
    middle p a c z ⬝ y ≈β applyP p a (tap c z) y (packet c z y) := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [applySub g,packet,sub,dropWk,fixed DeedProbe.safeI.1]
  exact .refl _

theorem middleEq (g : Scope 4 p) (a c z) :
    fn p a (tap c z) ≈β middle p a c z := by
  apply Conv.abs
  apply applyCongr g (.refl _) (.refl _) (.refl _)
  have e : wk (tap c z) = tap (wk c) (wk z) := by
    simp only [tap,packet,wk,ren,renRen,fixedRen DeedProbe.safeI.1]
    rfl
  rw [e]
  exact tapAt ..

theorem atI (g : Scope 4 p) (a c z) :
    middle p a c z ⬝ ident ≈β left p a c z := by
  apply (middleAt g ..).trans
  exact applyCongr g (.refl _) (.refl _) (.refl _)
    (((Conv.refl _).app (identity ident)).app (identity z))

theorem atV (g : Scope 4 p) (a c w) :
    middle p a c (eta w) ⬝ eta w ≈β
      right p a c (eta w) (w ⬝ eta w) (w ⬝ ident) := by
  apply (middleAt g ..).trans
  exact applyCongr g (.refl _) (.refl _) (.refl _)
    (((Conv.refl _).app (etaAt w ident)).app (etaAt w (eta w)))

theorem displayed (h : Scope 3 t) (g : Scope 4 p) (a c w) :
    uses t p a (tap c (eta w)) ≈β
      display t p a (eta w) (w ⬝ eta w) (w ⬝ ident) c := by
  apply evalCongr h (.refl _) (.refl _)
  apply ((Conv.refl _).app (middleEq g ..)).trans
  apply (tapAt ..).trans
  exact (((Conv.refl _).app (atI g ..)).app (atV g ..))

end FrontierResearch.Hierarchy.Nested
