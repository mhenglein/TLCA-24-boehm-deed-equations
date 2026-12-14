import FrontierResearch.Hierarchy.PointDispatchCube

/-! Translation by a single bit is defined by structural recursion
on the number of lower bits, before proving any group action laws. -/
namespace FrontierResearch.Hierarchy.Binary
open T Budget Program Realizers Rows Trace
local infixl:72 " ⬝ " => T.ap
attribute [local instance] material truth
variable (c : Controller)

def batch : Nat → Bits → T → T
  | 0, _, x => x
  | n+1, g, x =>
    if g n then Q c n (fun h => batch n h (batch n g x)) else batch n g x

def move (n : Nat) (x : T) := Q c n (fun h => batch c n h x)

theorem batchNext (n g x) :
    batch c (n+1) g x = if g n then move c n (batch c n g x) else batch c n g x := by
  rw [batch,move]

theorem boxGiven : Given (key c) := literal (gateData _).1

theorem batchMap : Maps (batch c) := by
  apply foldNat (f:=fun n rec' g x =>
    if g n then Q c n (fun h => rec' h (rec' g x)) else rec' g x)
  · exact arg.given.const.given
  · apply Maps.lam
    apply Maps.lam
    apply Maps.lam
    apply whenBit (arg.left.right.use arg.left.left.left)
    · apply boxMap (boxGiven c).const arg.left.left.left
      exact Maps.lam ((arg.left.left.left.right.use arg.right).use
        ((arg.left.left.left.right.use arg.left.left.right).use arg.left.right))
    · exact (arg.left.left.right.use arg.left.right).use arg.right
  · intros; rfl

theorem moveMap : Maps (move c) := by
  apply Maps.lam
  apply boxMap (boxGiven c).const arg.left
  exact Maps.lam ((((batchMap c).comp arg.left.left).use arg.right).use arg.left.right)

theorem tester :
    ∃ t, Closed t ∧ ∀ n x, t ⬝ num n ⬝ x ≈β move c n x := by
  obtain ⟨p,k,h⟩ := (moveMap c).given
  let body := invoke (invoke p (v 1)) (v 0)
  refine ⟨wrap 2 body,?_,fun n x => ?_⟩
  · have u := Plotkin.bigger k 2
    simp [body,invoke,Closed,u,ident]
  · have a := full 2 body (push x (one (num n)))
    simp only [body,subInvoke,fixed k] at a
    exact a.trans (show Path 0 _ (move c n x) from h n _ Path.nil x _ Path.nil).conv

def hidden (a b) := Y c 0 a b (fun _ => ident)
def machine := wrap 2 (hidden c (v 1) (v 0))

theorem machineClosed : Closed (machine c) := by
  have k : Scope 2 (key c) := Plotkin.bigger (gateData _).1 _
  have l := Plotkin.bigger (numClosed 0) 2
  have r := Plotkin.bigger (numClosed 1) 2
  simp [Closed,machine,hidden,Y,state,frame,vec,k,l,r,ident]

theorem machineRun (a b) : machine c ⬝ a ⬝ b ≈β hidden c a b := by
  have h := full 2 (hidden c (v 1) (v 0)) (push b (one a))
  have k : Closed (key c) := (gateData _).1
  simp only [hidden,Y,state,frame,vec,sub,fixed k,fixed (numClosed _)] at h
  exact h

theorem boxCongr {n} {f h : Data} (p : ∀ g, Below n g → f g ≈β h g) :
    Q c n f ≈β Q c n h := ((Conv.refl _).app (vecCongr p)).app (.refl _)

theorem stateCongr {n} {f h : Data} {a b u v} (p : a ≈β u) (q : b ≈β v)
    (e : ∀ g, Below n g → f g ≈β h g) : Y c n a b f ≈β Y c n u v h :=
  ((((Conv.refl _).app p).app q).app (vecCongr e)).app (.refl _)

theorem moveCongr (n) {x y} (e : x ≈β y) : move c n x ≈β move c n y := by
  suffices ∀ (n : Nat) g x y, x ≈β y → batch c n g x ≈β batch c n g y from
    boxCongr c fun g _ => this n g _ _ e
  clear e x y n
  intro n
  induction n with
  | zero => exact fun _ _ _ e => e
  | succ n ih =>
    intro g x y e
    rw [batch,batch]
    split
    · exact boxCongr c fun h _ => ih h _ _ (ih g _ _ e)
    · exact ih g x y e

end FrontierResearch.Hierarchy.Binary
