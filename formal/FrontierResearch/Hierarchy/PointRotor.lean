import FrontierResearch.Hierarchy.PointMerge

/-! Hidden state under a rigid head. A protected command advances the
state, retaining the transition function. Both fields may be open. -/
namespace FrontierResearch.Hierarchy.Rotation
open T Budget Trace Rows
local infixl:72 " ⬝ " => T.ap

def call (d f x : T) := d ⬝ d ⬝ f ⬝ x ⬝ ident
def source := wrap 3 (v 0 ⬝ (tag 0 ⬝ call (v 3) (v 2) (v 2 ⬝ v 1)))
def roll (f x) := call (Budget.gate source) f x

theorem subRoll (σ f x) : sub σ (roll f x) = roll (sub σ f) (sub σ x) := by
  simp only [roll,call,sub,fixed (gateData _).1]
  rfl

theorem change {f g x y} (p : f ≈β g) (q : x ≈β y) : roll f x ≈β roll g y :=
  (((Conv.refl _).app p).app q).app (.refl _)

theorem advance (f x) :
    Path 0 (result source ⬝ f ⬝ x ⬝ ident) (tag 0 ⬝ roll f (f ⬝ x)) := by
  have h := deliver 2 (tag 0 ⬝ call (v 3) (v 2) (v 2 ⬝ v 1))
    (fun _ => Budget.gate source) (push ident (push x (one f)))
  simp only [call,sub,fixed (tagClosed _)] at h
  exact joinFree h (Budget.identity _)

theorem expand (f x) : roll f x ≈β tag 0 ⬝ roll f (f ⬝ x) :=
  ((((release source).app _).app _).app _).conv.trans (advance ..).conv

theorem rigid (f x) : Rigid (roll f x) :=
  fun p e => rigidApp (rigidApp rigidLoop _) _ p ((expand ..).symm.trans e)

def iter (f x : T) : Nat → T
  | 0 => x
  | i+1 => f ⬝ iter f x i

def layers (t : T) : Nat → T
  | 0 => t
  | i+1 => tag 0 ⬝ layers t i

theorem layersIff (t u i) : layers t i ≈β layers u i ↔ t ≈β u := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih => rw [layers,layers,Merge.label,ih]

theorem shifted (f x i) : iter f (f ⬝ x) i = iter f x (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iter,ih]; rfl

theorem unroll (f x i) : roll f x ≈β layers (roll f (iter f x i)) i := by
  induction i generalizing x with
  | zero => exact .refl _
  | succ i ih =>
    rw [← shifted,layers]
    exact (expand ..).trans ((Conv.refl _).app (ih _))

/-- The first index counts the exposed J applications above this
subterm. Only the last command has the two state fields in sight. -/
inductive Track (f x : T) : Nat → T → Prop where
  | call {i g y} : f ≈β g → iter f x i ≈β y → Track f x i (roll g y)
  | next {i t} : Track f x (i+1) t → Track f x i (tag 0 ⬝ t)

variable {f g x y : T} {i : Nat}

theorem Track.matching {t} (h : Track f x i t) (k : Track g y i t) :
    f ≈β g ∧ ∃ j, iter f x j ≈β iter g y j := by
  induction h with
  | @call i _ _ a b =>
    cases k with
    | call c d => exact ⟨a.trans c.symm, i, b.trans d.symm⟩
  | next _ ih =>
    cases k with
    | next j => exact ih j

theorem Track.finish {p w q} (h : Track f x i p) (step : Step w p q) :
    ∃ t, Path 0 q t ∧ (w = false → q = t) ∧ Track f x i t := by
  induction h generalizing q with
  | @call i g y a b =>
    cases step with
    | app j m =>
      rw [still (p:=ident) trivial m.par]
      cases j with
      | app j u =>
        cases j with
        | app j v =>
          have c := a.trans v.par.conv
          have d := b.trans u.par.conv
          rcases opened j with rfl|⟨rfl,path⟩
          · exact ⟨_,.nil,fun _ => rfl,.call c d⟩
          · exact ⟨_,joinFree (((path.app _).app _).app _) (advance ..),by simp,
              .next (.call c (c.app d))⟩
  | next _ ih =>
    cases step with
    | app j m =>
      rw [tagStill j.par]
      obtain ⟨_,p,e,k⟩ := ih m
      exact ⟨_,p.arg _,fun b => congrArg (T.ap _) (e b),.next k⟩

end FrontierResearch.Hierarchy.Rotation
