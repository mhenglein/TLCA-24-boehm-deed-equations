import FrontierResearch.Decoder

namespace FrontierResearch.Arities
open T
local infixl:72 " ⬝ " => T.ap

def firstBody (k : Nat) : T := v k
def duplicateBody (k : Nat) : T := v k ⬝ v k

theorem firstInput (k : Nat) : Input (k+1) (firstBody k) := by
  simp [firstBody,Input,Neutral,Head]

theorem duplicateInput (k : Nat) : Input (k+1) (duplicateBody k) := by
  simp [duplicateBody,Input,Neutral,Head]

theorem firstEtaFree (k : Nat) : EtaFree (wrap (k+1) (firstBody k)) := by
  have aux : ∀ n i, EtaFree (wrap n (v i)) := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [wrap,EtaFree]
      refine ⟨ih,?_⟩
      intro f e
      cases n with
      | zero => cases e
      | succ n => cases e
  simpa [firstBody] using aux (k+1) k

theorem duplicateEtaFree (k : Nat) : EtaFree (wrap (k+1) (duplicateBody k)) := by
  have aux : ∀ n i, EtaFree (wrap n (v i ⬝ v i)) := by
    intro n i
    induction n with
    | zero => simp [EtaFree]
    | succ n ih =>
      simp only [wrap,EtaFree]
      refine ⟨ih,?_⟩
      intro f e
      cases n with
      | zero =>
        have ea : v i = v 0 := (ap.inj e).2
        have ei : i = 0 := v.inj ea
        subst i
        have ef : ren Nat.succ f = v 0 := (ap.inj e).1.symm
        cases f <;> simp at ef
      | succ n => cases e
  simpa [duplicateBody] using aux (k+1) k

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

def size : T → Nat
  | v _ => 1
  | ap f a => size f + size a + 1
  | lam b => size b + 1

theorem sizeWrap (k : Nat) (t : T) : size (wrap k t) = k + size t := by
  induction k with
  | zero => simp [wrap,size]
  | succ k ih => simp [wrap,size,ih,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem wrapDistinct {m n : Nat} (h : m < n) (t : T) :
    wrap m t ≠ wrap n t := by
  intro e
  have z := congrArg size e
  rw [sizeWrap,sizeWrap] at z
  omega

theorem firstOriginalFails {m n : Nat} (h : m < n) :
    ¬ Solves (wrap (m+1) (firstBody m))
      (wrap (n+1) (firstBody n)) selfLambda := by
  intro e
  have l : wrap m (sub (row m selfLambda) (firstBody m)) ≈β
      wrap n (sub (row n selfLambda) (firstBody n)) :=
    (changeSides (residual m (firstBody m) selfLambda)
      (residual n (firstBody n) selfLambda)).mp e
  have lm : sub (row m selfLambda) (firstBody m) = selfLambda := by
    change row m selfLambda m = selfLambda
    exact first selfLambdaClosed m
  have ln : sub (row n selfLambda) (firstBody n) = selfLambda := by
    change row n selfLambda n = selfLambda
    exact first selfLambdaClosed n
  rw [lm,ln] at l
  have wrapNormal : ∀ k, Normal (wrap k selfLambda) := by
    intro k
    induction k with
    | zero => exact selfLambdaNormal
    | succ k ih => exact ih
  have nm := wrapNormal m
  have nn := wrapNormal n
  exact wrapDistinct h selfLambda (uniqueNF nm nn l)

theorem duplicateOriginalSolves {m n : Nat} (h : m < n) :
    Solves (wrap (m+1) (duplicateBody m))
      (wrap (n+1) (duplicateBody n)) selfLambda := by
  apply (changeSides (residual m (duplicateBody m) selfLambda)
      (residual n (duplicateBody n) selfLambda)).mpr
  have lm : sub (row m selfLambda) (duplicateBody m) =
      selfLambda ⬝ selfLambda := by
    change row m selfLambda m ⬝ row m selfLambda m = selfLambda ⬝ selfLambda
    rw [first selfLambdaClosed m]
  have ln : sub (row n selfLambda) (duplicateBody n) =
      selfLambda ⬝ selfLambda := by
    change row n selfLambda n ⬝ row n selfLambda n = selfLambda ⬝ selfLambda
    rw [first selfLambdaClosed n]
  rw [lm,ln]
  have step : ∀ k, wrap k (selfLambda ⬝ selfLambda) ≈β
      wrap (k+1) (selfLambda ⬝ selfLambda) := by
    intro k
    induction k with
    | zero => exact selfApplication
    | succ k ih => exact ih.abs
  have le (d : Nat) : wrap m (selfLambda ⬝ selfLambda) ≈β
      wrap (m+d) (selfLambda ⬝ selfLambda) := by
    induction d with
    | zero => exact .refl _
    | succ d ih =>
      have e := step (m+d)
      simpa [Nat.add_assoc] using ih.trans e
  have e := le (n-m)
  rw [Nat.add_sub_of_le (Nat.le_of_lt h)] at e
  exact e

end FrontierResearch.Arities
