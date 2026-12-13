import FrontierResearch.Collapse
import FrontierResearch.Computable
import FrontierResearch.Recursors

/-! Structural computation at all simple result types. -/
namespace FrontierResearch.Program
open T Budget Trace Realizers Model
local infixl:72 " ⬝ " => T.ap

instance numbers : Model Nat where
  rel n t := Path 0 t (num n)
  back := joinFree

instance syntaxTrees : Model T where
  rel x t := Path 0 t (tree x)
  back := joinFree

variable {α β : Type} [Model α] [Model β]

theorem litNat (n : Nat) : Given n := ⟨num n,numClosed n,Path.nil⟩
theorem litTree (t : T) : Given t := ⟨tree t,treeClosed t,Path.nil⟩

/-- At run time a constructor argument may still have free administrative
steps to perform. Lift it through the newly added binders. -/
theorem putUnder {x y} (d : Nat) (h : Path 0 x y) (c : Closed y) :
    Path 0 (ren (· + d) x) y := by
  have e := h.lift (ren (· + d)) (fun i => i.rename _)
  rwa [fixedRen c] at e

theorem subUnder (d : Nat) (σ t) :
    sub (under d σ) (ren (· + d) t) = ren (· + d) (sub σ t) := Diagram.liftSub σ t d

theorem Maps.succ {f : α → Nat} (a : Maps f) : Maps (fun x => Nat.succ (f x)) := by
  obtain ⟨t,l⟩ := a
  refine ⟨wrap 3 (v 0 ⬝ (v 1 ⬝ ren (· + 3) t ⬝ ident)),fun x u e => ?_⟩
  rw [run,subWrap]
  simp only [sub,subUnder]
  exact ((((putUnder 3 (l x u e) (numClosed _)).arg (v 1)).app ident).arg (v 0)).abs.abs.abs

theorem Maps.var {f : α → Nat} (a : Maps f) : Maps (fun x => v (f x)) := by
  obtain ⟨t,l⟩ := a
  refine ⟨wrap 4 (v 0 ⬝ (v 3 ⬝ ren (· + 4) t ⬝ ident)),fun x u e => ?_⟩
  rw [run,subWrap]
  simp only [sub,subUnder]
  exact ((((putUnder 4 (l x u e) (numClosed _)).arg (v 3)).app ident).arg (v 0)).abs.abs.abs.abs

theorem Maps.binder {f : α → T} (a : Maps f) : Maps (fun x => T.lam (f x)) := by
  obtain ⟨t,l⟩ := a
  refine ⟨wrap 4 (v 0 ⬝ (v 1 ⬝ ren (· + 4) t ⬝ ident)),fun x u e => ?_⟩
  rw [run,subWrap]
  simp only [sub,subUnder]
  exact ((((putUnder 4 (l x u e) (treeClosed _)).arg (v 1)).app ident).arg (v 0)).abs.abs.abs.abs

theorem Maps.node {f g : α → T} (a : Maps f) (b : Maps g) :
    Maps (fun x => f x ⬝ g x) := by
  obtain ⟨t,l⟩ := a
  obtain ⟨q,m⟩ := b
  refine ⟨wrap 4 (v 0 ⬝ (v 2 ⬝ ren (· + 4) t ⬝ ident ⬝ ren (· + 4) q ⬝ ident)),
    fun x u e => ?_⟩
  rw [run,subWrap]
  simp only [sub,subUnder]
  have i := ((putUnder 4 (l x u e) (treeClosed _)).arg (v 2)).app ident
  have j := putUnder 4 (m x u e) (treeClosed _)
  exact (((applyFree i j).app ident).arg (v 0)).abs.abs.abs.abs

theorem numbersFold {p : Nat → β} {f : Nat → β → β} {z a}
    (first : rel (p 0) z) (step : rel f a) (eq : ∀ i, p (i+1) = f i (p i)) :
    rel p (recur (natAlg z a)) := by
  intro n x ex
  apply back (invokePath .nil (show Path 0 x (num n) from ex))
  clear x ex
  induction n with
  | zero => exact back (joinFree (natAlgPath ..) (zeroCase ..)) first
  | succ i h =>
    rw [eq]
    exact back (joinFree (natAlgPath ..) (joinFree (succCase ..) (goStepPath ..)))
      (step i _ Path.nil _ _ h)

theorem treesFold {p : T → β} {g : Nat → β} {f : β → β → β} {h : β → β} {u w z}
    (j : rel g u) (a : rel f w) (b : rel h z)
    (ev : ∀ i, p (v i) = g i) (ea : ∀ x y, p (ap x y) = f (p x) (p y))
    (el : ∀ x, p (lam x) = h (p x)) : rel p (recur (treeAlg u w z)) := by
  intro t x ex
  apply back (invokePath .nil (show Path 0 x (tree t) from ex))
  clear x ex
  induction t with
  | v i =>
    rw [ev]
    exact back (joinFree (treeAlgPath ..) (varCase ..)) (j i _ Path.nil)
  | ap _ _ l r =>
    rw [ea]
    exact back (joinFree (treeAlgPath ..) (joinFree (appCase ..) (goTwoPath ..)))
      (a _ _ l _ _ r)
  | lam _ l =>
    rw [el]
    exact back (joinFree (treeAlgPath ..) (joinFree (lamCase ..) (goPath ..))) (b _ _ l)


theorem natRec {p : α → Nat → β} {f : α → Nat → β → β}
    (z : Maps (fun x => p x 0)) (s : Maps f)
    (e : ∀ x i, p x (i+1) = f x i (p x i)) : Maps p := by
  obtain ⟨t,l⟩ := z
  obtain ⟨q,r⟩ := s
  refine ⟨recur (natAlg t q),fun x u j => ?_⟩
  rw [run,subRecur,subNatAlg]
  exact numbersFold (l x u j) (r x u j) (e x)

theorem treeRec {p : α → T → β} {g : α → Nat → β} {f : α → β → β → β} {h : α → β → β}
    (v0 : Maps g) (a : Maps f) (b : Maps h) (ev : ∀ x i, p x (v i) = g x i)
    (ea : ∀ x y z, p x (ap y z) = f x (p x y) (p x z))
    (el : ∀ x y, p x (lam y) = h x (p x y)) : Maps p := by
  obtain ⟨t,u⟩ := v0
  obtain ⟨q,w⟩ := a
  obtain ⟨l,r⟩ := b
  refine ⟨recur (treeAlg t q l),fun x m j => ?_⟩
  rw [run,subRecur,subTreeAlg]
  exact treesFold (u x m j) (w x m j) (r x m j) (ev x) (ea x) (el x)

theorem foldNat {p : Nat → β} {f : Nat → β → β}
    (z : Given (p 0)) (s : Maps f) (e : ∀ i, p (i+1) = f i (p i)) : Maps p :=
  ((natRec (p:=fun _ : Nat => p) z.const s.given.const (fun _ => e)).given.apply
    (litNat 0)).maps

theorem foldTree {p : T → β} {g : Nat → β} {f : β → β → β} {h : β → β}
    (v0 : Maps g) (a : Maps f) (b : Maps h) (ev : ∀ i, p (v i) = g i)
    (ea : ∀ y z, p (ap y z) = f (p y) (p z)) (el : ∀ y, p (lam y) = h (p y)) :
    Maps p :=
  ((treeRec (p:=fun _ : Nat => p) v0.given.const a.given.const b.given.const
    (fun _ => ev) (fun _ => ea) (fun _ => el)).given.apply (litNat 0)).maps

def choose {β : Type} (n : Nat) (z : β) (f : Nat → β) :=
  match n with
  | 0 => z
  | k+1 => f k

theorem Maps.test {p : α → Nat} {z : α → β} {f : α → Nat → β}
    (h : Maps p) (u : Maps z) (j : Maps f) :
    Maps (fun x => choose (p x) (z x) (f x)) := by
  have e : Maps (fun (x : α) (i : Nat) (_ : β) => f x i) := by
    apply Maps.lam
    apply Maps.lam
    exact (j.comp arg.left.left).use arg.left.right
  have m := natRec (p:=fun x n => choose n (z x) (f x)) u e (by intros; rfl)
  exact m.use h

theorem Maps.cond {p : α → Nat} {z u : α → β} (h : Maps p) (a : Maps z) (b : Maps u) :
    Maps (fun x => if p x = 0 then z x else u x) := by
  have e : Maps (fun x (_ : Nat) => u x) := Maps.lam (b.comp arg.left)
  have l : (fun x => if p x = 0 then z x else u x) =
      fun x => choose (p x) (z x) (fun _ => u x) := by
    funext x; cases p x <;> simp [choose]
  rw [l]
  exact h.test a e

end FrontierResearch.Program
