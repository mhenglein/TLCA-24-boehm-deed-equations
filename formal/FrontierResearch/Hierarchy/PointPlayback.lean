import FrontierResearch.Hierarchy.PointSignal

/-! A display with two readings. On the right use an arbitrary
solution, with no rigidity or normalization requirement. -/
namespace FrontierResearch.Hierarchy.Rotation
open T Rows Candidate Trace
open Hierarchy.Quotient (notLoopApp notAtom rigidTag)
local infixl:72 " ⬝ " => T.ap

inductive Display (a : T) : Nat → T → T → Prop where
  | name (i) : Display a 0 (v i) (v i)
  | abs {n p x} : Display a n p x → Display a (n+1) (lam p) (lam x)
  | app {n m p q x y} : Head p → Display a n p x → Display a m q y →
      Display a (n+m+1) (p ⬝ q) (x ⬝ y)
  | node {n m p q x y} : Display a n p x → Display a m q y →
      Display a (n+m+3) (Rotation.node p q) (a ⬝ x ⬝ y)

variable {a p q x y : T} {σ : Env} {n : Nat}

theorem exposed {p q} : ∃ t, sub σ (node p q) ≈β tag 0 ⬝ t := by
  rw [subNode]
  exact ⟨_,exposeNode ..⟩

theorem Display.rigid (h : Display a n p x) (k : Head p) (g : Tagged 1 σ) :
    Rigid (sub σ p) := by
  induction h with
  | name => exact hardVar _ g
  | abs => exact (k _ rfl).elim
  | app f _ _ ih _ => exact rigidApp (ih f) _
  | node =>
    rw [subNode]
    exact sealedRigid _ _

theorem Display.noLoop (h : Display a n p x) (g : Tagged 1 σ) : ¬ sub σ p ≈β loop := by
  intro e
  cases h with
  | name i =>
    rw [sub] at e
    rcases g.1 i with ⟨j,b⟩|⟨j,_,b⟩ <;> rw [b] at e
    · exact Reuse.closedVar (tagClosed 0).1 rigidLoop e.symm
    · exact notLoopApp rigidLoop e
  | abs => exact rigidLoop _ e.symm
  | app j f _ => exact notLoopApp (f.rigid j g) e
  | @node _ _ p q =>
    obtain ⟨_,w⟩ := exposed (p:=p) (q:=q) (σ:=σ)
    exact notLoopApp (rigidTag _) (w.symm.trans e)

theorem Display.noTag (h : Display a n p x) (g : Tagged 1 σ) :
    ¬ sub σ p ≈β tag 0 := by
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
  | @node _ _ p q =>
    obtain ⟨_,w⟩ := exposed (p:=p) (q:=q) (σ:=σ)
    exact notLoopApp rigidLoop (cancel (rigidTag _) rigidLoop (w.symm.trans e)).1

theorem Display.rename (c : Closed a) (h : Display a n p x) (f : Nat → Nat) :
    Display a n (ren f p) (ren f x) := by
  induction h generalizing f with
  | name => exact .name _
  | abs _ ih => exact .abs (ih _)
  | app j _ _ l r => exact .app (renHead j f) (l _) (r _)
  | @node _ _ p q x y _ _ l r =>
    have e (t) : ren f t = sub (fun i => v (f i)) t := by
      simpa using renSub t f v
    rw [e,subNode,← e,← e,ren,ren,fixedRen c]
    exact .node (l _) (r _)

def Below (a : T) (n : Nat) (σ : Env) := ∀ {i j p q x y}, i < n →
    Display a i p x → Display a j q y → sub σ p ≈β sub σ q → x ≈β y

theorem idView : Display a 1 ident ident := .abs (.name _)
theorem constView : Display a 2 (lam ident) (lam ident) := .abs idView

/-- Recover the premise of the law from the external test.
For a node invoke reflection on that node as a whole, with I on
the other side. Hence the strict bound is on the first view only. -/
theorem fromReturn {k} (h : Display a n p x) (g : Tagged 1 σ)
    (r : Below a k σ) (size : n < k) (e : Returns (sub σ p)) :
    ∃ t, x ≈β a ⬝ t ⬝ ident := by
  cases h with
  | name => exact (notAtom g (rigidTag _) (notLoopApp rigidLoop) e.symm).elim
  | abs => exact (rigidApp (rigidTag _) _ _ e.symm).elim
  | app j f _ => exact (f.noTag g (cancel (f.rigid j g) (rigidTag _) e).1).elim
  | node u v =>
    rw [subNode,nodeReturns] at e
    exact ⟨_,r size (.node u v) (.node u idView) (by rw [subNode,subNode]; exact e)⟩

end FrontierResearch.Hierarchy.Rotation
