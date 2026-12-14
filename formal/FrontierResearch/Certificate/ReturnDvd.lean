import FrontierResearch.Certificate.Cycle
import FrontierResearch.Certificate.Returns

/-! Count visible occurrences at the front, including reductions under
the leading variable. The first non-variable operator ends the count. -/
namespace FrontierResearch.Period
open T Church
local infixl:72 " ⬝ " => T.ap

def Layer (k r : Nat) (p : T) :=
  ∃ l f, Cycle k f ∧ p = times (v 0) (f ⬝ v 0) (l*k+r)

theorem Layer.path {k r p q d} (h : Layer k r p) (e : Run d p q) : Layer k r q := by
  induction e with
  | nil => exact h
  | step s _ ih =>
    apply ih
    obtain ⟨l,f,a,rfl⟩ := h
    obtain ⟨_,u,rfl⟩ := peelTimes _ s
    obtain ⟨i,g,b,rfl⟩ := (cycleFacts a).2 _ u
    refine ⟨i+l,g,b,?_⟩
    rw [← iterAdd,Nat.add_mul,Nat.add_assoc]

theorem lengthEq {k f g} (a : Cycle k f) (b : Cycle k g) (i j : Nat)
    (e : times (v 0) (f ⬝ v 0) i = times (v 0) (g ⬝ v 0) j) : i = j := by
  induction i generalizing j with
  | zero => cases j with
    | zero => rfl
    | succ => cases a <;> simp at e
  | succ _ ih => cases j with
    | zero => cases b <;> simp at e
    | succ => exact congrArg Nat.succ (ih _ (ap.inj e).2)

theorem return_dvd {k n : Nat} (h : rotor k ⬝ rotor k ⬝ v 0 ≈β
    times (v 0) (rotor k ⬝ rotor k ⬝ v 0) n) : k ∣ n := by
  have initial (m) : Layer k m (times (v 0) (rotor k ⬝ rotor k ⬝ v 0) m) :=
    ⟨0,_,.base,by rw [Nat.zero_mul,Nat.zero_add]⟩
  obtain ⟨_,_,_,a,b⟩ := h
  obtain ⟨i,_,f,x⟩ := (initial 0).path a
  obtain ⟨j,_,g,y⟩ := (initial n).path b
  have e := lengthEq f g _ _ (x.symm.trans y)
  have r : k ∣ j*k+n := e ▸ (show k ∣ i*k+0 from Nat.dvd_mul_left ..)
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_left k j)).mpr r

end FrontierResearch.Period
