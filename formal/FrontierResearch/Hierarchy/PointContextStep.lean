import FrontierResearch.Beta

/-! Axioms at a fixed name h. The index n of h increases under binders.
The law templates have all free indices filled with h. A use can have
any finite list of extra arguments, including other occurrences of h. -/
namespace FrontierResearch.Hierarchy.ContextTest
open T
local infixl:72 " ⬝ " => T.ap

abbrev Laws := T → T → Prop
def atName (n : Nat) (t : T) := sub (fun _ => v n) t

inductive Use (A : Laws) (n : Nat) : T → T → Prop where
  | base {p q} : (A p q ∨ A q p) → Use A n (atName n p) (atName n q)
  | more {p q} : Use A n p q → (a : T) → Use A n (p ⬝ a) (q ⬝ a)

section
variable {A : Laws} {n m : Nat} {p q r s t u : T}

theorem Use.flip (h : Use A n p q) : Use A n q p := by
  induction h with
  | base e => exact .base e.symm
  | more _ a ih => exact .more ih a

theorem Use.rename (h : Use A n p q) (f : Nat → Nat) :
    Use A (f n) (ren f p) (ren f q) := by
  induction h with
  | base e => simp only [atName,renSub,ren]; exact .base e
  | more _ _ ih => exact .more ih _

theorem Use.inst (h : Use A n p q) {σ : Env} (e : σ n = v m) :
    Use A m (sub σ p) (sub σ q) := by
  induction h with
  | base a => simp only [atName,subSub,sub,e]; exact .base a
  | more _ _ ih => exact .more ih _

end

/-- Auxiliary relation allowing changes and conversions on the right.
There is no transitivity or left conversion rule. -/
inductive Follow (A : Laws) : Nat → T → T → Prop where
  | name {n} (i) : Follow A n (v i) (v i)
  | app {n p q r s} : Follow A n p q → Follow A n r s → Follow A n (p ⬝ r) (q ⬝ s)
  | abs {n p q} : Follow A (n+1) p q → Follow A n (lam p) (lam q)
  | conv {n p q r} : Follow A n p q → q ≈β r → Follow A n p r
  | law {n p q r} : Follow A n p q → Use A n q r → Follow A n p r

variable {A : Laws} {n m : Nat} {p q r s t u : T}

theorem Follow.same (A n p) : Follow A n p p := by
  induction p generalizing n with
  | v => exact .name _
  | ap _ _ l r => exact .app (l _) (r _)
  | lam _ ih => exact .abs (ih _)

theorem Follow.rename (h : Follow A n p q) (f : Nat → Nat) :
    Follow A (f n) (ren f p) (ren f q) := by
  induction h generalizing f with
  | name => exact .name _
  | app _ _ l r => exact .app (l _) (r _)
  | abs _ ih => exact .abs (ih (up f))
  | conv _ g ih => exact .conv (ih f) (g.map _ (fun w => w.rename f))
  | law _ g ih => exact .law (ih f) (g.rename f)

theorem Follow.inst (h : Follow A n p q) {σ τ : Env} (e : τ n = v m)
    (a : ∀ i, Follow A m (σ i) (τ i)) : Follow A m (sub σ p) (sub τ q) := by
  induction h generalizing m σ τ with
  | name i => exact a i
  | app _ _ l r => exact .app (l e a) (r e a)
  | abs _ ih =>
    apply Follow.abs
    apply ih (τ:=ext τ) (σ:=ext σ) (by simp [ext,e])
    intro i
    cases i with
    | zero => exact .name _
    | succ i => exact (a i).rename Nat.succ
  | conv _ g ih => exact .conv (ih e a) (g.inst _)
  | law _ g ih => exact .law (ih e a) (g.inst e)

theorem Follow.consume (h : Follow A n (lam p) q) (g : Follow A n r s) :
    Follow A n (sub (one r) p) (q ⬝ s) := by
  generalize e : lam p = t at h
  induction h generalizing p with
  | name | app => cases e
  | abs j =>
    cases e
    refine .conv (j.inst (τ:=one s) (by rfl) ?_) (Par.beta (idle _) (idle _)).conv.symm
    intro i
    cases i with
    | zero => exact g
    | succ => exact .name _
  | conv _ b ih => exact .conv (ih g e) (b.app (.refl _))
  | law _ b ih => exact .law (ih g e) (b.more s)

theorem Follow.step (h : Follow A n p q) (a : Par p t) : Follow A n t q := by
  induction h generalizing t with
  | name => cases a; exact .name _
  | app _ _ l r =>
    cases a with
    | app x y => exact .app (l x) (r y)
    | beta x y => exact (l (.abs x)).consume (r y)
  | abs _ ih =>
    cases a with
    | abs x => exact .abs (ih x)
  | conv _ b ih => exact .conv (ih a) b
  | law _ b ih => exact .law (ih a) b

theorem Follow.run (h : Follow A n p q) {k} (a : Run k p t) : Follow A n t q := by
  induction a with
  | nil => exact h
  | step b _ ih => exact ih (h.step b)

end FrontierResearch.Hierarchy.ContextTest
