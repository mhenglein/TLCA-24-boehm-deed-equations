import FrontierResearch.Simple81.Endless

/-! The initial history records the second argument. Its closed tail
unfolds into one cell bearing exactly the chosen direct depth. -/
namespace FrontierResearch.Simple81.Tape
open T Rows Plotkin Orbit
local infixl:72 " ⬝ " => T.ap

variable {a b c x y z t : T}

theorem member (h : bag x y z ≈β bag a b c) : x ≈β a ∨ x ≈β b ∨ x ≈β c := by
  rcases twoCases h with ⟨e,_⟩|⟨e,_⟩
  · rcases threeCases e with ⟨j,_⟩|⟨_,_,j⟩|⟨_,j,_⟩
    · exact .inl j
    · exact .inr (.inr j)
    · exact .inr (.inl j)
  · rcases threeCases e with ⟨_,_,j⟩|⟨_,j,_⟩|⟨j,_⟩
    · exact .inr (.inr j)
    · exact .inr (.inl j)
    · exact .inl j

theorem cancelCell (h : bag x b c ≈β bag a b c) : x ≈β a := by
  rcases twoCases h with ⟨e,_⟩|⟨e,_⟩
  · rcases threeCases e with ⟨j,_⟩|⟨j,k,l⟩|⟨j,k,l⟩
    · exact j
    · exact l.trans (k.trans j)
    · exact k.trans (l.trans j)
  · rcases threeCases e with ⟨j,_,l⟩|⟨j,k,_⟩|⟨j,_⟩
    · exact l.trans j
    · exact k.trans j
    · exact j

theorem noFree (h : Closed x) : ¬v 0 ≈β x := by
  intro j
  have a := j.inst (fun _ => v 1)
  rw [sub,fixed h] at a
  cases uniqueNF (p:=v 0) (q:=v 1) trivial trivial (j.trans a.symm)

theorem noCall (h : Closed x) (t) : ¬v 0 ⬝ t ≈β x := by
  intro j
  have a := j.inst (fun _ => v 1)
  rw [sub,sub,fixed h] at a
  have e := (cancel (rigidVar 0) (rigidVar 1) (j.trans a.symm)).1
  cases uniqueNF (p:=v 0) (q:=v 1) trivial trivial e

def middle := root ⬝ root ⬝ edge
def cell (t) := bag t middle (t ⬝ root)

theorem closedMiddle : Closed middle := ⟨⟨shut,shut⟩,closedEdge⟩

theorem subCell (σ t) : sub σ (cell t) = cell (sub σ t) := by
  rw [cell,subBag,sub,fixed closedMiddle,fixed shut]
  rfl

theorem openCell (h : Closed x) : ¬cell (v 0) ≈β x := by
  intro j
  have a := j.inst (fun _ => v 1)
  rw [subCell,sub,fixed h] at a
  rcases member (j.trans a.symm) with e|e|e
  · cases uniqueNF (p:=v 0) (q:=v 1) trivial trivial e
  · exact noFree closedMiddle e
  · have s := e.inst (fun _ => v 1)
    simp only [sub,fixed shut] at s
    have vEq : v 0 ≈β v 1 := e.trans s.symm
    cases uniqueNF (p:=v 0) (q:=v 1) trivial trivial vEq

theorem cellIff {i j} (hi : i ≤ 1) (hj : j ≤ 1) :
    cell (direct i) ≈β cell (direct j) ↔ i = j := by
  constructor
  · intro h
    have e := (applied hi root).trans (applied hj root).symm
    exact (directIff hi hj).mp (cancelCell
      ((bagCongr (.refl _) (.refl _) e.symm).trans h))
  · rintro rfl; exact .refl _

def repeatCell (c) := lam (pair (Trace.wk c) (v 0 ⬝ v 0))
def tail (j) := repeatCell (cell (direct j)) ⬝ repeatCell (cell (direct j))
def start (j y) := pair (cell y) (tail j)

theorem unroll (j) : tail j ≈β start j (direct j) := by
  apply Conv.trans (beta ..)
  rw [subPair,Trace.dropWk]
  exact .refl _

theorem tailClosed (j) : Closed (tail j) := by
  have c : Closed (cell (direct j)) :=
    Shift.shutOfFixed (by intro σ; rw [subCell,fixed (closedDirect _)])
  have d : Closed (repeatCell (cell (direct j))) := by
    simp only [Closed,repeatCell,pair,Trace.wk,fixedRen c,Scope,ren]
    exact ⟨⟨by decide,bigger c 2⟩,by decide,by decide⟩
  exact ⟨d,d⟩

theorem subStart (σ j y) : sub σ (start j y) = start j (sub σ y) := by
  rw [start,subPair,subCell,fixed (tailClosed _)]
  rfl

theorem startClosed (i j) : Closed (start j (direct i)) :=
  Shift.shutOfFixed (by intro σ; rw [subStart,fixed (closedDirect _)])

theorem startIff {i j} (hi : i ≤ 1) (hj : j ≤ 1) :
    start j (direct i) ≈β tail j ↔ i = j := by
  constructor
  · intro e
    exact (cellIff hi hj).mp (pairInj (e.trans (unroll j))).1
  · rintro rfl; exact (unroll _).symm

end FrontierResearch.Simple81.Tape
