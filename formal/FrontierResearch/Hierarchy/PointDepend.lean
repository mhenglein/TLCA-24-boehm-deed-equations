import FrontierResearch.Hierarchy.PointHidden
import FrontierResearch.Hierarchy.PointErase

/-! A fresh parameter missing on one side can be removed from
the other before performing any expansions. This upgrades inner
independence to arbitrary terms. -/
namespace FrontierResearch.Hierarchy.Nested
open T Rows Trace Plotkin Contexts Candidate Expansion
local infixl:72 " ⬝ " => T.ap

def Ignores (p x) := ∀ k y r s, applyP p x k y r ≈β applyP p x k y s

variable {n : Nat} {c : Env} {t u p x : T}

theorem without (cx : Closed x) (g : Scope 4 p) (h : InnerFree p x) :
    ∃ w, applyP p x (v 0) (v 1) (v 2) ≈β w ∧ Scope 2 w := by
  have e : Mark 0 (applyP p x (v 0) (v 1) (v 2)) (applyP p x (eta (v 0)) probeV (v 2)) := by
    apply Mark.inside g
    exact four .name (.etaVar (Nat.zero_le _)) (.etaVar (Nat.zero_le _)) (.same x 0)
  have z : Scope 2 probeV := by simp [probeV,eta,wk]
  apply erase e h.symm
  apply scopeSub g
  apply four
  · exact ⟨by simp,z⟩
  · exact z
  · simp [quadEnv,tripleEnv,push,eta,wk]
  · exact bigger cx _

theorem ignores (cx : Closed x) (g : Scope 4 p) (h : InnerFree p x) : Ignores p x := by
  obtain ⟨w,e,q⟩ := without cx g h
  intro k y r s
  let f (z) := push k (push y (one z))
  have j (z) : applyP p x k y z ≈β sub (f z) w := by
    have v := e.inst (f z)
    rw [applySub g,fixed cx] at v
    exact v
  have i : sub (f r) w = sub (f s) w := by
    apply agree q
    intro a b
    match a with
    | 0 | 1 => rfl
    | _+2 => omega
  exact (j r).trans (by rw [i]; exact (j s).symm)

theorem law (cx : Closed x) (sx : Simple x) (g : Pattern p)
    (h : Passive 3 1 t) (i : Passive 3 1 u)
    (e : uses t p x (v 0) ≈β uses u p x (v 0)) :
    OuterFree t u x ∨ Ignores p x :=
  (nested cx sx g h i e).imp id (ignores cx g.1)

theorem point (hc : Markers (n+2) c) (cx : Closed x)
    (candidate : Point Closed (n+2) c x) (g : Pattern p)
    (h : Passive 3 1 t) (i : Passive 3 1 u)
    (e : uses t p x (v 0) ≈β uses u p x (v 0)) :
    OuterFree t u x ∨ Ignores p x :=
  (necessary hc cx candidate g h i e).imp id (ignores cx g.1)

end FrontierResearch.Hierarchy.Nested
