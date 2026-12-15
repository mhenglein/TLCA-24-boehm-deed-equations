import FrontierResearch.Simple81.Prefix

/-! The two previous cells force the one-step offset. Once it is
known, the designated replacement must be the right direct field. -/
namespace FrontierResearch.Simple81.Tape.Replace
open T Rows Plotkin Orbit
local infixl:72 " ⬝ " => T.ap

def opening (k) := shown (v 0) (bag (direct k) (v 0 ⬝ root ⬝ edge) (v 0 ⬝ edge))
def lhs (j i) := pair (item (v 0)) (initial j (direct i))
def rhs (j k) := pair (opening k) (initial j (v 0))
def left (j i n) :=
  history logbook (v 0 ⬝ edge) root (v 0 ⬝ root ⬝ edge) (lhs j i) n
def right (j k n) :=
  history logbook (root ⬝ edge) (v 0 ⬝ root ⬝ edge ⬝ edge)
    (v 0 ⬝ edge ⬝ edge) (rhs j k) n

theorem liveL (j i m) : ¬stable (left j i m) := by
  induction m with
  | zero => exact fun h => openItem (split h).1
  | succ m ih => exact fun h => ih (split h).2

theorem liveR (j k n) : ¬stable (right j k n) := by
  induction n with
  | zero => exact fun h => openItem (split (split h).2).1
  | succ n ih => exact fun h => ih (split h).2

theorem firstIff {k} (hk : k ≤ 1) :
    write (v 0 ⬝ edge) root (v 0 ⬝ root ⬝ edge) ≈β opening k ↔ k = 1 := by
  have c := writeCycle (v 0 ⬝ edge) root (v 0 ⬝ root ⬝ edge)
  constructor
  · intro h; exact (guard hk).mp (h.symm.trans c)
  · intro h; exact c.trans ((guard hk).mpr h).symm

theorem offset {i j m} (hi : i ≤ 1) (hj : j ≤ 1)
    (e : left j i m ≈β initial j (v 0)) : m = 0 ∧ i = j := by
  cases m with
  | zero => exact ⟨rfl,(initialIff hi hj).mp (pairInj e).2⟩
  | succ m => exact (liveL j i m (stableOfClosed (pairInj e).2 (closedStop _))).elim

theorem aligned {i j k m n} (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1)
    (h : left j i m ≈β right j k n) : i = j ∧ k = 1 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      have e : initial j (v 0) ≈β initial j (direct i) := (pairInj h).2.symm
      exact (openItem (split (stableOfClosed e (closedInitial ..))).1).elim
    | succ m =>
      obtain ⟨rfl,e⟩ := offset (m:=m) hi hj (pairInj h).2
      exact ⟨e,(firstIff hk).mp (pairInj h).1⟩
  | succ n ih =>
    cases m with
    | zero =>
      exact (liveR j k n (stableOfClosed (pairInj h).2.symm (closedInitial ..))).elim
    | succ m => exact ih (m:=m) (pairInj h).2

end FrontierResearch.Simple81.Tape.Replace
