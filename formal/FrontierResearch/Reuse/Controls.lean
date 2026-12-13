import FrontierResearch.Reuse.Answer

namespace FrontierResearch.Reuse
open T Rows Probe
local infixl:72 " ⬝ " => T.ap

theorem omegaWorks {n c} (hc : Markers (n+1) c) : SameX (n+1) c loop := by
  apply reuse hc (by simp [Closed,loop,delta]) rigidLoop
  rintro f a nf ⟨k,_,_,l,h⟩
  have unchanged : ∀ {j p}, Run j loop p → p = loop := by
    intro j p g
    induction j generalizing p with
    | zero => cases g; rfl
    | succ _ ih =>
      cases g with
      | step e r => cases loopStill e; exact ih r
  have r := neutral (s:=fun _ => loop) (fun _ => rigidLoop) (p:=f) ⟨nf.1,nf.2.1⟩
  obtain ⟨_,_,e,g,_⟩ := Rows.peel r h
  rw [unchanged l] at e
  exact r _ (by rw [← (ap.inj e).1] at g; exact g)

theorem identityFails {n c} (hc : Markers (n+2) c) : ¬ SameX (n+2) c ident :=
  fun h => h.rigid hc (by simp [Closed,ident]) _ (.refl _)

def extend := lam (v 0 ⬝ v 0 ⬝ ident)
def repeatI := extend ⬝ extend

inductive Chain : T → Prop where
  | start : Chain repeatI
  | more : Chain t → Chain (t ⬝ ident)

theorem Chain.head {t} (h : Chain t) : Head t := by
  cases h <;> simp [Head,repeatI]

theorem Chain.step {t u} (h : Chain t) (e : Par t u) : Chain u := by
  induction h generalizing u with
  | start =>
    have a : Normal extend := by simp [extend,Head,ident]
    cases e with
    | app l r => rw [still a l,still a r]; exact .start
    | beta l r => rw [still a r,still (p:=v 0 ⬝ v 0 ⬝ ident) a l]; exact .more .start
  | more h ih =>
    cases e with
    | app l r => rw [still (p:=ident) trivial r]; exact .more (ih l)
    | beta => exact (h.head _ rfl).elim

theorem returns : Rigid repeatI ∧ ¬ NoReturn repeatI := by
  constructor
  · rintro p ⟨_,_,_,l,h⟩
    obtain ⟨q,rfl,_⟩ := peelLam h
    have red {k u w} (e : Run k u w) (g : Chain u) : Chain w := by
      induction e with
      | nil => exact g
      | step t _ ih => exact ih (g.step t)
    exact (red l .start).head _ rfl
  · intro h
    exact h (v 0) ident (by simp [Head,ident])
      (Par.beta (idle (v 0 ⬝ v 0 ⬝ ident)) (idle extend)).conv

theorem rigidFailure {n c} (hc : Markers (n+2) c) :
    Closed repeatI ∧ Rigid repeatI ∧ ¬ SameX (n+2) c repeatI := by
  have hx : Closed repeatI := by simp [Closed,repeatI,extend,ident]
  exact ⟨hx,returns.1,fun h => returns.2 (h.noReturn hc hx)⟩

/-- At arity one the same X can work by identifying everything. -/
theorem unaryException (c) : ∃ x, Closed x ∧ SameX 1 c x ∧ ¬ Separates 1 x := by
  obtain ⟨x,hx,_,g⟩ := exampleAbsorbs
  have all {p} (h : Input 1 p) : sub (row 0 x) p ≈β x := by
    obtain ⟨i,xs,hi,_,e⟩ := DeedProbe.spine h
    rw [e,show i = 0 by omega,stackMap]
    exact absorbed g _
  have any {p q} (h : Input 1 p) (j : Input 1 q) : Solves (wrap 1 p) (wrap 1 q) x :=
    originalRow.mpr ((all h).trans (all j).symm)
  refine ⟨x,hx,?_,?_⟩
  · intro p q h j
    exact ((changeSides ((Conv.refl _).app (g (c 0))) ((Conv.refl _).app (g (c 0)))).symm).trans
      (unary c _ _ x).symm
  · intro h
    have a : Input 1 (v 0) := by simp [Input,Neutral,Head]
    have b : Input 1 (v 0 ⬝ v 0) := by simp [Input,Neutral,Head]
    cases h _ _ a b (any a b)

end FrontierResearch.Reuse
