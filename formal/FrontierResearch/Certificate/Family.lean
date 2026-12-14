import FrontierResearch.Certificate.Tags
import FrontierResearch.Certificate.Guard
import FrontierResearch.Existence.Certificates

/-! The hidden left side is fixed. On the right the same unary operation
is iterated. Every prefix variable occurs even at higher arities. -/
namespace FrontierResearch.Period
open T Trace Plotkin Rows Church Probe Universal Existence Diagram
local infixl:72 " ⬝ " => T.ap

def base (a b : T) := a ⬝ konst ⬝ (a ⬝ konst) ⬝ (b ⬝ source a)
def stepper (a b : T) := b ⬝ target a
def lhs (n) := base (v (n+1)) (spine n)
def stepAt (n) := stepper (v (n+1)) (spine n)
def rhs (n k) := times (stepAt n) (lhs n) k

theorem tagInputs (n : Nat) :
    Scope (n+2) (source (v (n+1))) ∧ Normal (source (v (n+1))) ∧
    Scope (n+2) (target (v (n+1))) ∧ Normal (target (v (n+1))) := by
  simp [source,target,triple,recordOf,pair,wheel,copy,wk,numberPart,ident,second,Head,up]

theorem family (n k) : Domain (n+2) (rhs n k) := by
  obtain ⟨a,b,c,d⟩ := tagInputs n
  have s := spineInput n
  have ef : etaCount (stepAt n) = 0 := by
    rw [stepAt,stepper,etaCount,countSpine]
    rfl
  have start : Input (n+2) (lhs n) := by
    simp [lhs,base,Input,Neutral,Head,konst,a,b,s.1,s.2.2]
    exact s.2.1
  have step : Input (n+2) (stepAt n) :=
    ⟨⟨s.1,c⟩,by simp [stepAt,stepper,Head],s.2.1,s.2.2,d⟩
  have z : etaCount (lhs n) = 0 := by
    simp only [lhs,base,etaCount,countSpine]
    rfl
  have aux : Input (n+2) (rhs n k) ∧ etaCount (rhs n k) = 0 ∧
      (∃ f x, rhs n k = f ⬝ x ∧ x ≠ v 0) ∧ ∀ i, i < n+2 → Occurs i (rhs n k) := by
    induction k with
    | zero =>
      refine ⟨start,z,⟨_,_,rfl,by simp⟩,?_⟩
      intro i hi
      by_cases e : i ≤ n
      · exact .inr (.inl (spineUses e))
      · exact .inl (.inr (.inl (show i = n+1 by omega)))
    | succ k ih =>
      obtain ⟨j,l,⟨f,x,h,_⟩,o⟩ := ih
      change Input _ (stepAt n ⬝ rhs n k) ∧ _
      refine ⟨⟨⟨step.1,j.1⟩,by simp [Head],step.2.1,step.2.2,j.2.2⟩,?_,
        ⟨stepAt n,rhs n k,rfl,by rw [h]; simp⟩,fun i hi => .inr (o i hi)⟩
      change etaCount (stepAt n ⬝ rhs n k) = 0
      rw [etaCount,ef,l]
  obtain ⟨i,t,⟨f,x,h,ne⟩,o⟩ := aux
  refine ⟨⟨i,(countZero _).mp ?_⟩,o⟩
  have u : rootEta (rhs n k) = 0 := (rootZero _).mpr fun _ eq =>
    ne (T.ap.inj (h.symm.trans eq)).2
  rw [countWrap u,t]

def Equation (a b : T) (k : Nat) := Returns (stepper a b) (base a b) k

theorem rowEq (n k) (s : Env) :
    sub s (lhs n) ≈β sub s (rhs n k) ↔ Equation (s (n+1)) (sub s (spine n)) k := by
  simp only [rhs,iterSub,lhs,stepAt,stepper,base,sub,subSource,subTarget,fixedI]
  rfl

theorem startEq {n k x} (cx : Closed x) :
    Original (n+2) (lhs n) (rhs n k) x ↔ Equation x (sub (row (n+1) x) (spine n)) k := by
  rw [Original,originalRow,rowEq,first cx]

/-- The free spine specializes to an arbitrary open term. -/
theorem specialize {n k x} (cx : Closed x) (e : Original (n+2) (lhs n) (rhs n k) x)
    (y : T) : Equation x y k := by
  let s : Env := fun _ => Observe.skip n y
  have g : sub s (sub (row (n+1) x) (spine n)) ≈β y := by
    rw [subSub,spine,subFeed,sub,tail (by omega)]
    exact Observe.skipRun n y _
  have j := Conv.inst ((startEq cx).mp e) s
  simp only [iterSub,base,stepper,sub,subSource,subTarget,fixed cx,fixedI] at j
  have a := ((Conv.refl (x ⬝ konst ⬝ (x ⬝ konst))).app (g.app (.refl (source x))))
  exact a.symm.trans (j.trans (iterCongr (g.app (.refl _)) a k))

theorem forceTags {n k x} (cx : Closed x)
    (e : Original (n+2) (lhs n) (rhs n (k+1)) x) : source x ≈β target x := by
  have a : Closed (x ⬝ konst) := ⟨cx,by simp [konst]⟩
  exact tagForced (w:=x ⬝ konst ⬝ (x ⬝ konst)) ⟨a,a⟩ (shutSource cx)
    (specialize cx e (v 0))

end FrontierResearch.Period
