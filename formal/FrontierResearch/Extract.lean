import FrontierResearch.Folds

/-! Reconstruct the actual syntax, preserving arbitrary redexes in
the emitted tree. The represented environment may be open. -/
namespace FrontierResearch.Program
open T Budget Realizers Trace
local infixl:72 " ⬝ " => T.ap

def fresh (e : T) := lambda (v 0 ⬝ v 1 ⬝ wk (wk e) ⬝ ident)
def lookup := lambda (lambda (invoke (v 0) (v 1)))
def combine := lambda (lambda (lambda (invoke (v 2) (v 0) ⬝ invoke (v 1) (v 0))))
def bindOne := lambda (lambda (lam (invoke (v 2) (fresh (v 0)))))
def evaluator := recur (treeAlg lookup combine bindOne)
def read (p e : T) := invoke (invoke evaluator p) e

def Presents (e : T) (σ : Env) := ∀ i, Path 0 (invoke e (num i)) (σ i)

theorem subFresh (σ e) : sub (ext σ) (fresh e) = fresh (sub σ e) := by
  simp only [fresh,subLambda,sub,throughWk]
  rfl

theorem nextEnv {e σ} (h : Presents e σ) : Presents (fresh e) (ext σ) := by
  intro i
  apply joinFree (supply ..)
  simp only [sub,one,dropWk]
  cases i with
  | zero => exact zeroCase ..
  | succ i =>
    apply joinFree (succCase ..)
    have j := (h i).lift wk (fun g => g.rename _)
    unfold invoke at j
    simp only [wk,ren,fixedRen (numClosed _)] at j
    exact j

theorem byIndex (x e) : Path 0 (invoke (invoke lookup x) e) (invoke e x) := by
  apply joinFree (invokePath (supply ..) .nil)
  rw [subLambda]
  apply joinFree (supply ..)
  simp only [subInvoke,sub,ext,one,dropWk]
  exact .nil

theorem byPair (f x e) :
    Path 0 (invoke (invoke (invoke combine f) x) e) (invoke f e ⬝ invoke x e) := by
  apply joinFree (invokePath (invokePath (supply ..) .nil) .nil)
  rw [subLambda,subLambda]
  apply joinFree (invokePath (supply ..) .nil)
  rw [subLambda]
  apply joinFree (supply ..)
  simp only [subInvoke,sub,ext,one,dropWk,throughWk]
  exact .nil

theorem byLambda (b e) :
    Path 0 (invoke (invoke bindOne b) e) (lam (invoke (wk b) (fresh e))) := by
  apply joinFree (invokePath (supply ..) .nil)
  rw [subLambda]
  apply joinFree (supply ..)
  simp only [subInvoke,sub,subFresh,ext,one,dropWk,throughWk]
  exact .nil

theorem stableEvaluator (σ : Env) : sub σ evaluator = evaluator := by
  rw [evaluator,subRecur,subTreeAlg]
  rfl

theorem renEvaluator (r) : ren r evaluator = evaluator := by
  have e := renSub evaluator r v
  rw [subId,stableEvaluator] at e
  exact e

theorem extract (p : T) {σ e} (j : Presents e σ) : Path 0 (read (tree p) e) (sub σ p) := by
  induction p generalizing σ e with
  | v i =>
    apply joinFree (invokePath (joinFree (treeAlgPath ..) (varCase ..)) .nil)
    exact joinFree (byIndex ..) (j _)
  | ap f x l r =>
    apply joinFree (invokePath (joinFree (treeAlgPath ..)
      (joinFree (appCase ..) (goTwoPath ..))) .nil)
    exact joinFree (byPair ..) (applyFree (l j) (r j))
  | lam b l =>
    apply joinFree (invokePath (joinFree (treeAlgPath ..)
      (joinFree (lamCase ..) (goPath ..))) .nil)
    apply joinFree (byLambda ..)
    change Path 0 (lam (invoke (wk (invoke evaluator (tree b))) (fresh e))) _
    rw [show wk (invoke evaluator (tree b)) = invoke evaluator (tree b) by
      simp only [wk,invoke,ren,renEvaluator,fixedRen (treeClosed b)]; rfl]
    exact (l (nextEnv j)).abs

def realize (p d : T) := read p (lambda (wk d))

theorem realizeSub (σ p d) :
    sub σ (realize p d) = realize (sub σ p) (sub σ d) := by
  simp only [realize,read,subInvoke,subLambda,stableEvaluator,throughWk]

theorem materialize {p x} (h : Path 0 x (tree p)) (d) :
    Path 0 (realize x d) (run p d) := by
  apply joinFree (invokePath (invokePath .nil h) .nil)
  apply extract
  intro i
  have a := supply (wk d) (num i)
  rwa [dropWk] at a

/-- A fresh binder must not capture a free name in the payload.
Neither occurrence of Ω below is evaluated by the interpreter. -/
theorem captureCheck :
    Path 0 (realize (tree (lam (lam (v 2 ⬝ v 1)))) (v 0 ⬝ loop))
      (lam (lam (v 2 ⬝ loop ⬝ v 1))) ∧
    Path 0 (realize (tree (ident ⬝ v 0)) loop) (ident ⬝ loop) :=
  ⟨materialize (p:=lam (lam (v 2 ⬝ v 1))) .nil _,materialize (p:=ident ⬝ v 0) .nil _⟩

end FrontierResearch.Program
