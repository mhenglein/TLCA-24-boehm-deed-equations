import FrontierResearch.Hierarchy.PointInner
import FrontierResearch.Hierarchy.PointOuter

/-! Necessity for a use of k hidden below a local y. The
following result first retains the two η-expansions. -/
namespace FrontierResearch.Hierarchy.Nested
open T Rows Trace Plotkin Contexts Candidate
local infixl:72 " ⬝ " => T.ap

variable {n : Nat} {c : Env} {t u p x : T}

theorem coupled (cx : Closed x) (g : Scope 4 p) (h : Scope 3 t) (i : Scope 3 u)
    (e : uses t p x (v 0) ≈β uses u p x (v 0)) :
    value (request t p) x (v 0 ⬝ ident) ≈β value (request u p) x (v 0 ⬝ ident) := by
  rw [atValue cx g h,atValue cx g i]
  have y := e.inst (one (tap (v 0) probeV))
  rw [usesSub h g,usesSub i g,fixed cx] at y
  exact ((displayed h g x (v 0) (v 1)).symm.trans
    (y.trans (displayed i g x (v 0) (v 1)))).abs

theorem nested (cx : Closed x) (sx : Simple x) (g : Pattern p)
    (h : Passive 3 1 t) (i : Passive 3 1 u)
    (e : uses t p x (v 0) ≈β uses u p x (v 0)) :
    OuterFree t u x ∨ InnerFree p x := by
  have j := select cx sx (ready g h) (ready g i) (coupled cx g.1 h.1 i.1 e)
  rw [atValue cx g.1 h.1,atValue cx g.1 i.1] at j
  exact dichotomy cx g.1 h.1 i.1 ((wrap_iff 1 _ _).mp j)

theorem necessary (hc : Markers (n+2) c) (cx : Closed x)
    (point : Point Closed (n+2) c x) (g : Pattern p)
    (h : Passive 3 1 t) (i : Passive 3 1 u)
    (e : uses t p x (v 0) ≈β uses u p x (v 0)) :
    OuterFree t u x ∨ InnerFree p x :=
  nested cx ((simpleIff cx).mp (twoTests hc cx point)) g h i e

/-- The inner expression is a t, with t = k y, and the outer
comparison asks whether a k equals a (k (λy.a (k y))). -/
def Feeds (x) := x ⬝ v 0 ≈β x ⬝ (v 0 ⬝ lam (wk x ⬝ (v 1 ⬝ v 0)))

theorem constant (cx : Closed x) (sx : Simple x) (e : Feeds x) (r s) :
    x ⬝ r ≈β x ⬝ s := by
  have g : Pattern (v 3 ⬝ v 0) := by
    simp [Pattern,applyP,quadEnv,tripleEnv,push,one,Head]
  have a : Passive 3 1 (v 2 ⬝ v 1) := by simp [Passive,Interpolate.put,ident,Head]
  have b : Passive 3 1 (v 2 ⬝ v 0) := by simp [Passive,Interpolate.put,Head]
  rcases nested cx sx g a b e with h|h
  · change x ⬝ eta (v 0) ≈β x ⬝ v 2 at h
    have j (t) := h.inst (push ident (push ident (one t)))
    have f (t) : x ⬝ eta ident ≈β x ⬝ t := by
      simpa only [sub,subEta,fixed cx,push,one] using j t
    exact (f r).symm.trans (f s)
  · change x ⬝ (v 0 ⬝ probeV) ≈β x ⬝ v 2 at h
    have j (t) := h.inst (push ident (push ident (one t)))
    have f (t) : x ⬝ (ident ⬝ eta ident) ≈β x ⬝ t := by
      simpa only [probeV,sub,subEta,fixed cx,push,one] using j t
    exact (f r).symm.trans (f s)

end FrontierResearch.Hierarchy.Nested
