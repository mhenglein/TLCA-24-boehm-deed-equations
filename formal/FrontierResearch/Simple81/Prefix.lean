import FrontierResearch.Simple81.Replace

/-! In the recorded left prefix, the term B B distinguishes each
direct instance from all the alternative cells. -/
namespace FrontierResearch.Simple81.Tape.Replace
open T Rows Plotkin Orbit Pool
local infixl:72 " ⬝ " => T.ap

def shown (y t) := label root (y ⬝ root ⬝ edge) (y ⬝ edge) t
def item (y) := shown root (cell y)
def stop (j) := repeatCell (item (direct j)) ⬝ repeatCell (item (direct j))
def initial (j y) := pair (item y) (stop j)

theorem subShown (σ y t) : sub σ (shown y t) = shown (sub σ y) (sub σ t) := by
  simp only [shown,subLabel,sub,fixed shut,fixed closedEdge]

theorem subItem (σ y) : sub σ (item y) = item (sub σ y) := by
  rw [item,subShown,fixed shut,subCell]; rfl

theorem opens (j) : stop j ≈β initial j (direct j) := by
  apply Conv.trans (beta ..)
  rw [subPair,Trace.dropWk]
  exact .refl _

theorem closedStop (j) : Closed (stop j) := by
  have c : Closed (item (direct j)) :=
    Shift.shutOfFixed (by intro σ; rw [subItem,fixed (closedDirect _)])
  have d : Closed (repeatCell (item (direct j))) := by
    simp only [Closed,repeatCell,pair,Trace.wk,fixedRen c,Scope,ren]
    exact ⟨⟨by decide,bigger c 2⟩,by decide,by decide⟩
  exact ⟨d,d⟩

theorem subInitial (σ j y) : sub σ (initial j y) = initial j (sub σ y) := by
  rw [initial,subPair,subItem,fixed (closedStop _)]
  rfl

theorem closedInitial (j i) : Closed (initial j (direct i)) :=
  Shift.shutOfFixed (by intro σ; rw [subInitial,fixed (closedDirect _)])

theorem avoids {t a b c} (x : ¬t ⬝ root ≈β edge)
    (y : ¬t ⬝ root ≈β a) (z : ¬t ⬝ root ≈β b) (w : ¬t ⬝ root ≈β c) :
    ¬Hit (alt b c) (alt c a) (alt a b) (cell t) := by
  have test {f g} (l : ¬t ⬝ root ≈β f) (r : ¬t ⬝ root ≈β g)
      (e : cell t ≈β alt f g) : False := by
    have h := member ((Orbit.reverse ..).trans e)
    exact h.elim x fun j => j.elim l r
  exact fun k => k.elim (test z w) fun j => j.elim (test w y) (test y z)

theorem unmarked {i} (hi : i ≤ 1) :
    ¬Hit (alt middle (root ⬝ edge)) (alt (root ⬝ edge) root) (alt root middle)
      (cell (direct i)) := by
  have a := applied hi root
  have ne : ¬root ≈β edge := rigid _
  apply avoids
  · exact fun e => rigidApp rigid _ _ (a.symm.trans e)
  · intro e
    exact ne (cancel rigid (rigidApp (rigidApp rigid _) _)
      (a.symm.trans (e.trans unfoldRoot))).2
  · intro e
    exact ne (cancel rigid (rigidApp rigid _) (a.symm.trans e)).2
  · intro e
    exact ne (cancel rigid rigid (a.symm.trans e)).2

theorem initialIff {i j} (hi : i ≤ 1) (hj : j ≤ 1) :
    initial j (direct i) ≈β stop j ↔ i = j := by
  constructor
  · intro h
    exact (cellIff hi hj).mp (reflect (unmarked hi) (pairInj (h.trans (opens j))).1)
  · rintro rfl; exact (opens _).symm

theorem openItem : ¬stable (item (v 0)) := by
  intro h
  rw [stable,subItem] at h
  have ne := avoids (noCall closedEdge root) (noCall shut root)
    (noCall closedMiddle root) (noCall (show Closed (root ⬝ edge) from ⟨shut,closedEdge⟩) root)
  apply unstable
  rw [stable,subCell]
  exact reflect ne h

end FrontierResearch.Simple81.Tape.Replace
