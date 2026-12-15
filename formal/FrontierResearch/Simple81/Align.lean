import FrontierResearch.Simple81.Wheel

/-! Compare a left history plain with a right history. The closed tail
pins their relative lengths, even at an arbitrarily late meeting. -/
namespace FrontierResearch.Simple81.Tape
open T Rows Plotkin Orbit
local infixl:72 " ⬝ " => T.ap

def left (j i m) := history plain (v 0) middle (v 0 ⬝ root) (start j (direct i)) m
def right (j k n) :=
  history plain (direct k) (v 0 ⬝ root ⬝ edge) (v 0 ⬝ edge) (start j (v 0)) n

/-- Equality to a closed term implies stability under replacing
the free name by I. This weak property passes to both components. -/
def stable (t : T) := t ≈β sub (fun _ => ident) t

theorem stableOfClosed {x y} (h : x ≈β y) (c : Closed y) : stable x := by
  have j := h.inst (fun _ => ident)
  rw [fixed c] at j
  exact h.trans j.symm

theorem split {x y} (h : stable (pair x y)) : stable x ∧ stable y := by
  rw [stable,subPair] at h
  exact pairInj h

theorem unstable : ¬stable (cell (v 0)) :=
  openCell (Commands.substituted (σ:=fun _ => ident) (n:=0) (by simp [ident]) _)

theorem openLeft (j i m) : ¬stable (left j i (m+1)) := by
  induction m with
  | zero => exact fun h => unstable (split h).1
  | succ m ih => exact fun h => ih (split h).2

theorem openRight (j k n) : ¬stable (right j k n) := by
  induction n with
  | zero => exact fun h => unstable (split h).1
  | succ n ih => exact fun h => ih (split h).2

theorem directRight {i j k} (hk : k ≤ 1) (e : left j i 2 ≈β right j k 1) : k = 0 := by
  have g : bag (direct k) (v 0 ⬝ root ⬝ edge) (v 0 ⬝ edge) ≈β
      bag (v 0 ⬝ edge) (middle ⬝ edge) (v 0 ⬝ root ⬝ edge) :=
    (pairInj e).1.symm
  rcases member g with a|a|a
  · exact (noCall (closedDirect k) _ a.symm).elim
  · exact (directIff hk (k:=0) (by decide)).mp (a.trans unfoldRoot.symm)
  · have b := a.inst (fun _ => v 1)
    simp only [sub,fixed (closedDirect k),fixed shut,fixed closedEdge] at b
    have w := (cancel (rigidApp (rigidVar 0) _) (rigidApp (rigidVar 1) _)
      (a.symm.trans b)).1
    have f := (cancel (rigidVar 0) (rigidVar 1) w).1
    cases uniqueNF (p:=v 0) (q:=v 1) trivial trivial f

theorem aligned {i j k m n} (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1)
    (h : left j i m ≈β right j k n) :
    m = n+1 ∧ i = j ∧ (n ≠ 0 → k = 0) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact (openRight j k _ (stableOfClosed h.symm (startClosed ..))).elim
    | succ m =>
      have e : left j i m ≈β tail j := (pairInj h).2
      cases m with
      | zero => exact ⟨rfl,(startIff hi hj).mp e,fun b => (b rfl).elim⟩
      | succ m => exact (openLeft j i m (stableOfClosed e (tailClosed _))).elim
  | succ n ih =>
    cases m with
    | zero => exact (openRight j k _ (stableOfClosed h.symm (startClosed ..))).elim
    | succ m =>
      obtain ⟨rfl,e,l⟩ := ih (m:=m) (pairInj h).2
      refine ⟨rfl,e,fun _ => ?_⟩
      cases n with
      | zero => exact directRight hk h
      | succ n => exact l (Nat.succ_ne_zero _)

end FrontierResearch.Simple81.Tape
