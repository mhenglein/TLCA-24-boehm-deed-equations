import FrontierResearch.Certificate.ReturnDvd
import FrontierResearch.Certificate.Family
import FrontierResearch.Certificate.Numeral

/-! The positive powers have one solution class per divisor ≥ 2. -/
namespace FrontierResearch.Period
open T Plotkin Rows Church Existence
local infixl:72 " ⬝ " => T.ap

def candidate (j : Nat) := pair (rotor (j+2)) (numeral j)

theorem candidateClosed (j) : Closed (candidate j) :=
  Observe.pairScope (rotorClosed _) (regular _).1

theorem arithmetic {u j} (h : Represents u j) : Commutes u ∧ AtId u := by
  have shift (f x) : times f (f ⬝ x) j = f ⬝ times f x j := by
    clear h
    induction j with
    | zero => rfl
    | succ j ih => simp only [times,ih]
  have atI (x) : times ident x j ≈β x := by
    clear h shift
    induction j with
    | zero => exact .refl _
    | succ j ih => exact (identity _).trans ih
  refine ⟨?_,(h ident _).trans (atI _)⟩
  have g := h (v 1) (v 1 ⬝ v 0)
  rw [shift] at g
  exact g.trans ((Conv.refl _).app (h _ _).symm)

theorem build {u j} (cu : Closed u) (h : Represents u j) :
    recordOf u ≈β candidate j := by
  apply pairCongr
  · simp only [wheel,Trace.wk,fixedRen cu]
    exact ((Conv.refl _).app ((Conv.refl _).app
      (h (v 0) (v 1 ⬝ v 1 ⬝ v 0)))).abs.abs
  · simp only [copy,Trace.wk,fixedRen cu]
    exact (((Conv.refl _).app (arithmetic h).2).trans (h (v 1) (v 0))).abs.abs

theorem genuineTags (j) : source (candidate j) ≈β target (candidate j) := by
  have c := candidateClosed j
  have a : numberPart (candidate j) ≈β numeral j := secondOf ..
  have b : Represents (numberPart (candidate j)) j :=
    fun f x => ((a.app (.refl f)).app (.refl x)).trans (Church.run ..)
  exact (tags c).mpr ⟨(build (shutPart c) b).symm,arithmetic b⟩

theorem forced {n k x} (cx : Closed x)
    (e : Original (n+2) (lhs n) (rhs n (k+1)) x) : ∃ j, x ≈β candidate j := by
  obtain ⟨a,b,c⟩ := (tags cx).mp (forceTags cx e)
  obtain ⟨j,h⟩ := numeralOfTests (shutPart cx) b c
  exact ⟨j,a.trans (build (shutPart cx) h)⟩

theorem testCandidate {j k b z} (a : b ⬝ source (candidate j) ≈β z) :
    Equation (candidate j) b k ↔ Returns z (rotor (j+2) ⬝ rotor (j+2) ⬝ z) k := by
  have r : candidate j ⬝ konst ≈β rotor (j+2) := firstOf ..
  have e := (r.app r).app a
  have g := ((Conv.refl b).app (genuineTags j).symm).trans a
  exact changeSides e (iterCongr g e k)

theorem switch {m p q x y} (e : x ≈β y) :
    Original m p q x ↔ Original m p q y :=
  changeSides ((Conv.refl _).app e) ((Conv.refl _).app e)

/-- The equation at power zero is reflexive. For every positive power
the exact set of solutions is indexed by its non-unit divisors. -/
theorem divisors {n k x} (cx : Closed x) :
    Original (n+2) (lhs n) (rhs n (k+1)) x ↔
      ∃ j, j+2 ∣ k+1 ∧ x ≈β candidate j := by
  constructor
  · intro e
    obtain ⟨j,h⟩ := forced cx e
    have eq := (switch h).mp e
    have a := specialize (candidateClosed _) eq (Observe.skip 1 (v 0))
    have z : Observe.skip 1 (v 0) ⬝ source (candidate j) ≈β v 0 :=
      Observe.skipRun 1 (v 0) (one (source (candidate j)))
    exact ⟨j,return_dvd ((testCandidate z).mp a),h⟩
  · rintro ⟨j,dv,h⟩
    apply (switch h).mpr
    apply (startEq (candidateClosed _)).mpr
    apply (testCandidate (.refl _)).mpr
    exact Returns.mul (Period.turn (j+2) _) dv

theorem negative (n) : ¬ HasSolution (n+2) (lhs n) (rhs n 1) := by
  rintro ⟨x,cx,e⟩
  obtain ⟨j,dv,_⟩ := (divisors cx).mp e
  have := Nat.le_of_dvd (by decide) dv
  omega

theorem unique {k} (prime : Prime k) (n) : Single (n+2) (lhs n) (rhs n k) := by
  obtain ⟨ge,h⟩ := prime
  obtain ⟨l,rfl⟩ : ∃ l, k = l+2 := ⟨k-2,by omega⟩
  refine ⟨_,candidateClosed l,?_⟩
  intro x cx
  rw [divisors cx]
  constructor
  · rintro ⟨j,dv,e⟩
    have := h _ (by omega) dv
    rwa [show l = j by omega]
  · exact fun e => ⟨l,Nat.dvd_refl _,e⟩

end FrontierResearch.Period
