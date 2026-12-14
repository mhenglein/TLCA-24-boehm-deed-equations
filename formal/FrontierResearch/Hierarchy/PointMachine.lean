import FrontierResearch.Hierarchy.PointMerge
import FrontierResearch.Hierarchy.PointGround

/-! Implement a self-referential reader A t = J (h A t).
The two administrative identities give the main call a distinct
arity from the two protected commands in the merger. -/
namespace FrontierResearch.Hierarchy.OpenLaw
open T Trace Budget Merge
local infixl:72 " ⬝ " => T.ap

structure Op where
  run : T → T → T
  subst : ∀ σ a p, sub σ (run a p) = run (sub σ a) (sub σ p)
  congr : ∀ {a b p q}, a ≈β b → p ≈β q → run a p ≈β run b q

instance : CoeFun Op (fun _ => T → T → T) := ⟨Op.run⟩

structure Model where
  op : Op
  x : T
  closed : Closed x
  abstracted : Plotkin.eta x ≈β x
  reflects : ∀ p q, op x p ≈β op x q → x ⬝ p ≈β x ⬝ q

def box (t) := tag 1 ⬝ t
def applyGate (d t) := d ⬝ d ⬝ t ⬝ ident ⬝ ident
def useGate (d) := lam (applyGate (wk d) (v 0))
def job (o : Op) := wrap 3 (v 0 ⬝ box (o (useGate (v 3)) (v 2)))
def call (o : Op) := applyGate (Budget.gate (job o))
def reader (o : Op) := useGate (Budget.gate (job o))

variable {o : Op} {p q r s : T}

theorem applySub (σ d t) :
    sub σ (applyGate d t) = applyGate (sub σ d) (sub σ t) := rfl

theorem useSub (σ d) : sub σ (useGate d) = useGate (sub σ d) := by
  rw [useGate,sub,applySub,throughWk]
  rfl

theorem boxSub (σ t) : sub σ (box t) = box (sub σ t) := rfl

theorem callSub (σ o t) : sub σ (call o t) = call o (sub σ t) := by
  rw [call,applySub,fixed (gateData _).1]

theorem shut (o) : Closed (reader o) := by
  have h := (gateData (job o)).1
  simpa [reader,useGate,applyGate,wk,fixedRen h,ident] using
    (show Scope 1 (Budget.gate (job o)) from Plotkin.bigger h 1)

theorem readerApp (o t) : reader o ⬝ t ≈β call o t := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [applySub,dropWk]
  exact .refl _

theorem openCall (o t) : Path 0 (result (job o) ⬝ t ⬝ ident ⬝ ident)
    (box (o (reader o) t)) := by
  have h := deliver 2 (box (o (useGate (v 3)) (v 2))) (fun _ => Budget.gate (job o))
    (push ident (push ident (one t)))
  rw [sub,boxSub,o.subst,useSub] at h
  exact joinFree h (Budget.identity _)

theorem unfoldReader (o t) : reader o ⬝ t ≈β box (o (reader o) t) :=
  (readerApp o t).trans (((((release (job o)).app t).app ident).app ident).conv.trans
    (openCall o t).conv)

theorem diffF (o) : Budget.gate (job o) ≠ Budget.gate progF := by intro e; cases e
theorem diffG (o) : Budget.gate (job o) ≠ Budget.gate progG := by intro e; cases e
theorem diffFG : Budget.gate progF ≠ Budget.gate progG := by intro e; cases e

end FrontierResearch.Hierarchy.OpenLaw
