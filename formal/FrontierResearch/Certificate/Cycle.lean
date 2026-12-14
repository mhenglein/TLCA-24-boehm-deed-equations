import FrontierResearch.Church

namespace FrontierResearch.Period
open T FrontierResearch.Church
local infixl:72 " ⬝ " => T.ap

def rotor (k : Nat) :=
  lam (lam (times (v 0) (ap (ap (v 1) (v 1)) (v 0)) k))

theorem rotorClosed (k) : Closed (rotor k) := by
  change Scope 2 (times (v 0) (ap (ap (v 1) (v 1)) (v 0)) k)
  induction k with
  | zero => simp
  | succ k ih => simp [times, ih]

theorem turn (k) (z : T) :
    ap (ap (rotor k) (rotor k)) z ≈β
      times z (ap (ap (rotor k) (rotor k)) z) k := by
  have step (f : T) (j : Nat) :
      sub (push z (push f v))
        (times (v 0) (ap (ap (v 1) (v 1)) (v 0)) j) =
      times z (ap (ap f f) z) j := by
    induction j with
    | zero => simp [times, push, sub, rotor]
    | succ j ih =>
      change z ⬝ sub (push z (push f v))
          (times (v 0) (ap (ap (v 1) (v 1)) (v 0)) j) =
        z ⬝ times z (ap (ap f f) z) j
      rw [ih]
  let a : Env := push z (push (rotor k) v)
  have e := full 2 (times (v 0) (ap (ap (v 1) (v 1)) (v 0)) k) a
  change ap (ap (rotor k) (rotor k)) z ≈β
    sub a (times (v 0) (ap (ap (v 1) (v 1)) (v 0)) k) at e
  rw [show a = push z (push (rotor k) v) by rfl, step (rotor k) k] at e
  exact e

end FrontierResearch.Period
