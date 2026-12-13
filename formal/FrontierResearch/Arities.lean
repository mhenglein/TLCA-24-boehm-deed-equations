import FrontierResearch.OneEta

namespace FrontierResearch.Arities
open T Universal
local infixl:72 " ⬝ " => T.ap

def firstBody (k : Nat) : T := v k
def duplicateBody (k : Nat) : T := v k ⬝ v k

theorem firstInput (k : Nat) : Input (k+1) (firstBody k) := by
  simp [firstBody,Input,Neutral,Head]

theorem duplicateInput (k : Nat) : Input (k+1) (duplicateBody k) := by
  simp [duplicateBody,Input,Neutral,Head]

theorem firstEtaFree (k : Nat) : EtaFree (wrap (k+1) (firstBody k)) := by
  apply (countZero _).mp
  rw [countWrap (t:=firstBody k) (by rfl)]
  rfl

theorem duplicateEtaFree (k : Nat) : EtaFree (wrap (k+1) (duplicateBody k)) := by
  have clean : rootEta (duplicateBody k) = 0 := by cases k <;> rfl
  apply (countZero _).mp
  rw [countWrap clean]
  rfl

def selfLambda : T := lam (lam (v 1 ⬝ v 1))

theorem selfLambdaClosed : Closed selfLambda := by
  simp [selfLambda,Closed]

theorem selfLambdaNormal : Normal selfLambda := by
  simp [selfLambda,Normal,Head]

theorem selfApplication : selfLambda ⬝ selfLambda ≈β
    lam (selfLambda ⬝ selfLambda) := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  apply Conv.abs
  change ren Nat.succ selfLambda ⬝ ren Nat.succ selfLambda ≈β
    selfLambda ⬝ selfLambda
  exact .refl _

theorem firstOriginalFails {m n : Nat} (h : m < n) :
    ¬ Solves (wrap (m+1) (firstBody m))
      (wrap (n+1) (firstBody n)) selfLambda := by
  intro e
  have l := (changeSides (residual m _ _) (residual n _ _)).mp e
  simp only [firstBody,sub,first selfLambdaClosed] at l
  have nf (k) : Normal (wrap k selfLambda) := by
    induction k with
    | zero => exact selfLambdaNormal
    | succ k ih => exact ih
  have height (k) : ht (wrap k selfLambda) = ht selfLambda + k := by
    induction k <;> simp_all only [wrap,ht,Nat.add_zero,Nat.add_succ]
  have same := congrArg ht (uniqueNF (nf m) (nf n) l)
  rw [height,height] at same
  omega

theorem duplicateOriginalSolves (m n : Nat) :
    Solves (wrap (m+1) (duplicateBody m))
      (wrap (n+1) (duplicateBody n)) selfLambda := by
  apply (changeSides (residual m _ _) (residual n _ _)).mpr
  simp only [duplicateBody,sub,first selfLambdaClosed]
  have fixedPoint (k) : selfLambda ⬝ selfLambda ≈β wrap k (selfLambda ⬝ selfLambda) := by
    induction k with
    | zero => exact .refl _
    | succ k ih => exact selfApplication.trans ih.abs
  exact (fixedPoint m).symm.trans (fixedPoint n)

end FrontierResearch.Arities
