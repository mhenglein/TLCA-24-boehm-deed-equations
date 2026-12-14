import FrontierResearch.Hierarchy.PointToken

/-! Ordinary rigid applications and data nodes. Give a node
room for one guarded application and the two fixed constants. -/
namespace FrontierResearch.Hierarchy.Diagonal
open T Rows Candidate Trace
open FrontierResearch.Hierarchy.Quotient (notLoopApp notAtom rigidTag)
local infixl:72 " ⬝ " => T.ap

inductive Display : Nat → T → Prop
  | name (i) : Display 0 (v i)
  | abs {n p} : Display n p → Display (n+1) (lam p)
  | app {n m p q} : Head p → Display n p → Display m q → Display (n+m+1) (p ⬝ q)
  | node {i j k l p q r t} : Display i p → Display j q → Display k r → Display l t →
      Display (i+j+k+l+3) (token p q r t)

variable {p q r t : T} {σ : Env} {n m : Nat}

theorem Display.rigid (h : Display n p) (a : Head p) (g : Tagged 1 σ) :
    Rigid (sub σ p) := by
  induction h with
  | name i => exact hardVar i g
  | abs => exact (a _ rfl).elim
  | app j _ _ f _ => exact rigidApp (f j) _
  | node =>
    rw [subToken]
    exact rigidApp (rigidTag 0) _

theorem Display.noLoop (h : Display n p) (g : Tagged 1 σ) : ¬ sub σ p ≈β loop := by
  intro e
  cases h with
  | name i =>
    rw [sub] at e
    rcases g.1 i with ⟨j,b⟩|⟨j,_,b⟩ <;> rw [b] at e
    · exact Reuse.closedVar (tagClosed 0).1 rigidLoop e.symm
    · exact notLoopApp rigidLoop e
  | abs => exact rigidLoop _ e.symm
  | app j f _ => exact notLoopApp (f.rigid j g) e
  | node =>
    rw [subToken] at e
    exact notLoopApp (rigidTag 0) e

theorem Display.noTag (h : Display n p) (g : Tagged 1 σ) : ¬ sub σ p ≈β tag 0 := by
  intro e
  cases h with
  | name i =>
    rw [sub] at e
    rcases g.1 i with ⟨j,b⟩|⟨j,h,b⟩ <;> rw [b] at e
    · exact Reuse.appVar rigidLoop e.symm
    · have lab : labels 0 j ≈β labels 0 0 := by simpa [labels] using e
      obtain ⟨_,_,_,l,r⟩ := lab
      have z := (labelsTagged 0).2
        ((frozenVar (labelsTagged 0) l).symm.trans (frozenVar (labelsTagged 0) r))
      omega
  | abs => exact rigidTag _ _ e.symm
  | app j f _ => exact f.noLoop g (cancel (f.rigid j g) rigidLoop e).1
  | node =>
    rw [subToken] at e
    exact notLoopApp rigidLoop (cancel (rigidTag _) rigidLoop e).1

theorem Display.rename (h : Display n p) (f : Nat → Nat) : Display n (ren f p) := by
  induction h generalizing f with
  | name i => exact .name _
  | abs _ ih => exact .abs (ih _)
  | app j _ _ a b => exact .app (renHead j f) (a _) (b _)
  | @node _ _ _ _ p q r t _ _ _ _ a b c d =>
    have e (x) : ren f x = sub (fun i => v (f i)) x := by
      simpa using renSub x f v
    rw [e,subToken]
    rw [← e,← e,← e,← e]
    exact .node (a _) (b _) (c _) (d _)

def Fits (p : T) := ∃ n, Display n p

theorem Fits.shift (h : Fits p) : Fits (wk p) := ⟨_,h.choose_spec.rename _⟩

theorem Fits.abs (h : Fits p) : Fits (lam p) := ⟨_,.abs h.choose_spec⟩

theorem Fits.apply (h : Fits p) (j : Fits q) (f : Head p) :
    Fits (p ⬝ q) := ⟨_,.app f h.choose_spec j.choose_spec⟩

theorem Fits.node (a : Fits p) (b : Fits q) (c : Fits r) (d : Fits t) :
    Fits (token p q r t) :=
  ⟨_,.node a.choose_spec b.choose_spec c.choose_spec d.choose_spec⟩

end FrontierResearch.Hierarchy.Diagonal
