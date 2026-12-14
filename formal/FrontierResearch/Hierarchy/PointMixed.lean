import FrontierResearch.Hierarchy.PointBar
import FrontierResearch.Hierarchy.PointPositive

/-! Two equations with an internal expansion in the second.
The first field forces erasure if the outer head is rigid. -/
namespace FrontierResearch.Hierarchy.Diagonal
open T Rows Plotkin Trace
local infixl:72 " ⬝ " => T.ap

def last (i : Bool) (b : T) := if i then eta b else b
def triple (a b x : T) (i j : Bool) :=
  lhs a (x ⬝ b) ((x ⬝ b) ⬝ (x ⬝ last i b)) (if j then lam ident else ident)
def guard (a : T) (j : Bool) := lam (wk a ⬝ if j then ident else v 0)
def body (a b : T) (i j : Bool) :=
  b ⬝ guard a j ⬝ lam (triple (wk a) (wk b) (v 0) i j)
def side (n : Nat) := body (v (n+1)) (v 0)
def Bit (a b : T) (i : Bool) := body a b i false ≈β body a b i true
def Needs (a : T) := guard a false ≈β guard a true

variable {a b u : T} {n : Nat} {i : Bool}

theorem input (n i j) : Input (n+2) (side n i j) := by
  cases i <;> cases j <;>
    simp [Input,side,body,guard,triple,last,lhs,Neutral,Head,eta,wk,ident]

theorem lastSub (σ i b) : sub σ (last i b) = last i (sub σ b) := by
  cases i <;> simp [last,eta,throughWk,ext]

theorem tripleSub (σ a b x i j) :
    sub σ (triple a b x i j) = triple (sub σ a) (sub σ b) (sub σ x) i j := by
  cases j <;> simp only [triple,lhs,sub,lastSub] <;> rfl

theorem sideSub (σ n i j) :
    sub σ (side n i j) = body (σ (n+1)) (σ 0) i j := by
  cases j <;> simp only [side,body,guard,sub,tripleSub,throughWk] <;> rfl

theorem original (ca : Closed a) (n i) :
    Solves (wrap (n+2) (side n i false)) (wrap (n+2) (side n i true)) a ↔
      Bit a (v 0) i := by
  rw [Probe.originalRow,sideSub,sideSub,first ca,tail (show 0 < n+1 by omega)]
  rfl

theorem bitIff (g : Rigid b) (a i) :
    Bit a b i ↔ Needs a ∧
      Test (wk a) (v 0 ⬝ wk b) ((v 0 ⬝ wk b) ⬝ (v 0 ⬝ last i (wk b))) := by
  constructor
  · intro e
    obtain ⟨f,k⟩ := cancel (rigidApp g _) (rigidApp g _) e
    exact ⟨(cancel g g f).2,(wrap_iff 1 _ _).mp k⟩
  · rintro ⟨h,f⟩
    exact ((Conv.refl _).app h).app f.abs

theorem diagonal (g : Rigid b) (e : Bit a b i) :
    Test a (v 0) (v 0 ⬝ v 0) := by
  have z : triple (wk a) (wk b) (v 0) i false ≈β
      triple (wk a) (wk b) (v 0) i true := ((bitIff g _ _).mp e).2
  have h := z.inst (one (lam (v 1)))
  simp only [tripleSub,dropWk,sub,one] at h
  have erase (p) : lam (v 1) ⬝ p ≈β v 0 := (Par.beta (idle _) (idle _)).conv
  exact (testCongr (.refl _) (erase b) ((erase b).app (erase (last i b)))).mp h

theorem sameAtLambda (a) (h : ∃ p, b ≈β lam p) : Bit a b false ↔ Bit a b true := by
  · obtain ⟨p,e⟩ := h
    have k := e.map wk (fun g => g.rename _)
    have z : eta (wk b) ≈β wk b := (etaCongr k).trans ((etaLam _).trans k.symm)
    have f (j) : body a b true j ≈β body a b false j :=
      (Conv.refl _).app (((Conv.refl _).app
        ((Conv.refl _).app ((Conv.refl _).app z))).app (.refl _)).abs
    exact ⟨fun u => (f false).trans (u.trans (f true).symm),
      fun u => (f false).symm.trans (u.trans (f true))⟩

theorem coincide (ca : Closed a) (rule : Rule a) (b) : Bit a b false ↔ Bit a b true := by
  by_cases h : ∃ p, b ≈β lam p
  · exact sameAtLambda a h
  · have g : Rigid b := fun p d => h ⟨p,d⟩
    have step {i j} (e : Bit a b i) : Bit a b j := by
      refine (bitIff g _ _).mpr ⟨((bitIff g _ _).mp e).1,?_⟩
      rw [show wk a = a from fixedRen ca _]
      exact rule (diagonal g e) _ _
    exact ⟨step,step⟩

theorem slide (b : Slide.Law) (l : Normal b.firstSide) (r : Normal b.secondSide) (i) :
    Rule (b.closedRow i) :=
  readRule (b.closed i) (Slide.valid b.exposes b.keeps l r)
    ((Slide.interpreted b.exposes b.keeps).slot b.k ctx 0 i)

end FrontierResearch.Hierarchy.Diagonal
