import FrontierResearch.Gate

/-! A tiny simply typed language compiled to narrow paths. Environments
and function arguments may themselves be open lambda terms. -/
namespace FrontierResearch.Program
open T Budget Trace
local infixl:72 " ⬝ " => T.ap

def invoke (f x : T) := f ⬝ x ⬝ ident
def lambda (b : T) := lam (lam (v 0 ⬝ wk b))

theorem supply (b x) : Path 0 (invoke (lambda b) x) (sub (one x) b) := by
  have a := deliver 1 (wk b) v (push ident (one x))
  rw [subId] at a
  have e : sub (fill 2 (push ident (one x)) v) (wk b) = sub (one x) b := by
    rw [wk,subRen]
    congr 1
  rw [sub,e] at a
  exact joinFree a (identity _)

theorem subLambda (σ p) : sub σ (lambda p) = lambda (sub (ext σ) p) := by
  simp only [lambda,sub,throughWk,ext]

theorem subInvoke (σ f x) : sub σ (invoke f x) = invoke (sub σ f) (sub σ x) := rfl

theorem invokePath {f g x y} (a : Path 0 f g) (b : Path 0 x y) :
    Path 0 (invoke f x) (invoke g y) := (applyFree a b).app _

def tuple (x y : T) := lam (v 0 ⬝ wk x ⬝ wk y ⬝ ident)
def see (j : Nat) (x : T) := x ⬝ wrap 3 (v 0 ⬝ v j)

theorem subTuple (σ x y) : sub σ (tuple x y) = tuple (sub σ x) (sub σ y) := by
  simp only [tuple,sub,throughWk]
  rfl

theorem seePair (j) (x y) :
    Path 0 (see j (tuple x y)) (fill 3 (push ident (push y (one x))) v j) := by
  apply joinFree (freeBeta (b:=v 0 ⬝ wk x ⬝ wk y ⬝ ident) (.inr .many))
  simp only [sub,dropWk]
  have m := deliver 2 (v j) v (push ident (push y (one x)))
  rw [subId] at m
  exact joinFree m (identity _)

class Model (α : Type) where
  rel : α → T → Prop
  back : ∀ {x u v}, Path 0 u v → rel x v → rel x u

open Model
variable {α β γ δ : Type} [Model α] [Model β] [Model γ] [Model δ]

instance functions : Model (α → β) where
  rel f t := ∀ x u, rel x u → rel (f x) (invoke t u)
  back h j x u e := back (invokePath h .nil) (j x u e)

instance products : Model (α × β) where
  rel p t := rel p.1 (see 2 t) ∧ rel p.2 (see 1 t)
  back h j := ⟨back (h.app _) j.1,back (h.app _) j.2⟩

theorem together {a : α} {b : β} {u v} (x : rel a u) (y : rel b v) :
    rel (a,b) (tuple u v) := ⟨back (seePair 2 u v) x,back (seePair 1 u v) y⟩

/-- Simultaneous instantiation of all free variables by the environment. -/
def run (t u : T) := sub (fun _ => u) t

def Maps (f : α → β) :=
  ∃ t, ∀ x u, rel x u → rel (f x) (run t u)

def Given (a : α) := ∃ t, Closed t ∧ rel a t

theorem arg : Maps (fun a : α => a) := ⟨v 0,fun _ _ h => h⟩

theorem Given.const {b : β} (i : Given b) : Maps (fun _ : α => b) := by
  obtain ⟨t,ht,h⟩ := i
  refine ⟨t,fun _ _ _ => ?_⟩
  rwa [run,fixed ht]

theorem Maps.comp {f : β → γ} {g : α → β} (a : Maps f) (b : Maps g) :
    Maps (fun x => f (g x)) := by
  obtain ⟨p,e⟩ := a
  obtain ⟨q,h⟩ := b
  refine ⟨run p q,fun x u l => ?_⟩
  unfold run
  rw [subSub]
  exact e _ _ (h _ _ l)

theorem Maps.use {f : α → β → γ} {g : α → β} (a : Maps f) (b : Maps g) :
    Maps (fun x => f x (g x)) := by
  obtain ⟨p,e⟩ := a
  obtain ⟨q,h⟩ := b
  exact ⟨invoke p q,fun x u l => e x u l _ _ (h _ _ l)⟩

theorem Maps.both {f : α → β} {g : α → γ} (a : Maps f) (b : Maps g) :
    Maps (fun x => (f x,g x)) := by
  obtain ⟨p,e⟩ := a
  obtain ⟨q,h⟩ := b
  refine ⟨tuple p q,fun x u l => ?_⟩
  rw [run,subTuple]
  exact together (e x u l) (h x u l)

theorem Maps.left {f : α → β × γ} (a : Maps f) : Maps (fun x => (f x).1) := by
  obtain ⟨p,e⟩ := a
  exact ⟨see 2 p,fun x u l => (e x u l).1⟩

theorem Maps.right {f : α → β × γ} (a : Maps f) : Maps (fun x => (f x).2) := by
  obtain ⟨p,e⟩ := a
  exact ⟨see 1 p,fun x u l => (e x u l).2⟩

theorem Maps.lam {f : α → β → γ} (a : Maps (fun p : α × β => f p.1 p.2)) : Maps f := by
  obtain ⟨t,h⟩ := a
  refine ⟨lambda (run t (tuple (v 1) (v 0))),fun x u e y v j => ?_⟩
  simp only [run,subLambda,subSub,subTuple,sub,ext]
  apply back (supply ..)
  simp only [subSub,subTuple,dropWk,sub,one]
  exact h _ _ (together e j)

theorem Maps.given {f : α → β} (a : Maps f) : Given f := by
  obtain ⟨t,h⟩ := a
  let p := run t (v 0)
  have bounded : Scope 1 p := by
    obtain ⟨_,s⟩ := Diagram.finiteScope t
    exact scopeSub s (by simp)
  refine ⟨lambda p,⟨Nat.zero_lt_succ _,Observe.rise bounded⟩,fun x u e => ?_⟩
  apply back (supply ..)
  rw [show p = sub (fun _ => v 0) t from rfl,subSub]
  exact h x u e

theorem Given.apply {f : α → β} {x : α} (a : Given f) (b : Given x) : Given (f x) := by
  obtain ⟨p,g,h⟩ := a
  obtain ⟨q,k,l⟩ := b
  exact ⟨invoke p q,⟨⟨g,k⟩,Nat.zero_lt_succ _⟩,h x q l⟩

theorem Given.maps {f : α → β} (a : Given f) : Maps f := a.const.use arg

/-- Self application is allowed here. It always applies a double
abstraction and never needs to open a protected D D. -/
def self (b : T) := lambda (invoke (wk b) (invoke (v 0) (v 0)))
def recur (b : T) := invoke (self b) (self b)

theorem subRecur (σ b) : sub σ (recur b) = recur (sub σ b) := by
  simp only [recur,self,subInvoke,subLambda,throughWk,sub,ext]

theorem roll (b) : Path 0 (recur b) (invoke b (recur b)) := by
  unfold recur
  apply joinFree (supply _ _)
  rw [subInvoke,dropWk]
  exact .nil

def go (f x : T) := lambda (invoke (wk f) (invoke (wk x) (v 0)))
def goTwo (f x : T) := lambda (go (invoke (wk f) (invoke (wk x) (v 0))) (wk x))
def goStep (f x : T) := lambda (invoke (invoke (wk f) (v 0)) (invoke (wk x) (v 0)))

theorem subGo (σ f x) : sub σ (go f x) = go (sub σ f) (sub σ x) := by
  simp only [go,subLambda,subInvoke,throughWk,sub,ext]

theorem subGoTwo (σ f x) : sub σ (goTwo f x) = goTwo (sub σ f) (sub σ x) := by
  simp only [goTwo,subLambda,subGo,subInvoke,throughWk,sub,ext]

theorem subGoStep (σ f x) : sub σ (goStep f x) = goStep (sub σ f) (sub σ x) := by
  simp only [goStep,subLambda,subInvoke,throughWk,sub,ext]

theorem goPath (f x a) : Path 0 (invoke (go f x) a) (invoke f (invoke x a)) := by
  apply joinFree (supply _ _)
  simp only [subInvoke,dropWk,sub,one]
  exact .nil

theorem goTwoPath (f x a b) : Path 0 (invoke (invoke (goTwo f x) a) b)
    (invoke (invoke f (invoke x a)) (invoke x b)) := by
  apply joinFree (invokePath (supply _ _) .nil)
  simp only [subGo,subInvoke,dropWk,sub,one]
  exact goPath ..

theorem goStepPath (f x a) : Path 0 (invoke (goStep f x) a) (invoke (invoke f a) (invoke x a)) := by
  apply joinFree (supply _ _)
  simp only [subInvoke,dropWk,sub,one]
  exact .nil

def natAlg (z f : T) :=
  lambda (lambda (v 0 ⬝ wk (wk z) ⬝ goStep (wk (wk f)) (v 1) ⬝ ident))
def treeAlg (g f h : T) :=
  lambda (lambda (v 0 ⬝ wk (wk g) ⬝ goTwo (wk (wk f)) (v 1) ⬝ go (wk (wk h)) (v 1) ⬝ ident))

theorem subNatAlg (σ z f) : sub σ (natAlg z f) = natAlg (sub σ z) (sub σ f) := by
  simp only [natAlg,subLambda,sub,throughWk,subGoStep]
  rfl

theorem subTreeAlg (σ g f h) :
    sub σ (treeAlg g f h) = treeAlg (sub σ g) (sub σ f) (sub σ h) := by
  simp only [treeAlg,subLambda,sub,throughWk,subGoTwo,subGo]
  rfl

theorem natAlgPath (z f x) : Path 0 (invoke (recur (natAlg z f)) x)
    (x ⬝ z ⬝ goStep f (recur (natAlg z f)) ⬝ ident) := by
  apply joinFree (invokePath (roll _) .nil)
  apply joinFree (invokePath (supply _ _) .nil)
  rw [subLambda]
  apply joinFree (supply _ _)
  simp only [sub,throughWk,dropWk,subGoStep,ext,one]
  exact .nil

theorem treeAlgPath (g f h x) : Path 0 (invoke (recur (treeAlg g f h)) x)
    (x ⬝ g ⬝ goTwo f (recur (treeAlg g f h)) ⬝ go h (recur (treeAlg g f h)) ⬝ ident) := by
  apply joinFree (invokePath (roll _) .nil)
  apply joinFree (invokePath (supply _ _) .nil)
  rw [subLambda]
  apply joinFree (supply _ _)
  simp only [sub,throughWk,dropWk,subGo,subGoTwo,ext,one]
  exact .nil

end FrontierResearch.Program
