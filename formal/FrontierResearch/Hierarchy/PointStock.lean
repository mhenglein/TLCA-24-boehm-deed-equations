import FrontierResearch.Hierarchy.PointPebble

/-! Simultaneous readings at a closed tag and a free name. Fixed
pieces stay literal. The flag records use of the tag in the display,
regardless of whether the same term occurs inside a fixed piece. -/
namespace FrontierResearch.Hierarchy.Stock
open T Rows
local infixl:72 " ⬝ " => T.ap

inductive View (R : T → Prop) (a : T) : Nat → Bool → T → T → Prop where
  | base {s n} : R s → View R a n false s s
  | localName {n} (i) : View R a n false (v i) (v i)
  | token (n) : View R a n true a (v n)
  | app {n j k p q u v} : Rigid p → View R a n j p u → View R a n k q v →
      View R a n (j || k) (p ⬝ q) (u ⬝ v)
  | abs {n j p u} : View R a (n+1) j p u → View R a n j (lam p) (lam u)

def Occurrence (R : T → Prop) (a s : T) :=
  ∃ n p u, View R a n true p u ∧ s ≈β p

def Safe (R : T → Prop) (a : T) := ∀ s, R s → ¬ Occurrence R a s

variable {R : T → Prop} {a p q s u w : T} {n : Nat} {j k : Bool}

theorem View.fixed (h : View R a n j p u) (e : j = false) : p = u := by
  induction h with
  | base | localName => rfl
  | token => contradiction
  | abs _ ih => rw [ih e]
  | app _ _ _ l r =>
    rw [Bool.or_eq_false_iff] at e
    rw [l e.1,r e.2]

theorem View.constant (h : View R a n j p u) (g : Safe R a) (c : R s) (e : s ≈β p) :
    s ≈β u := by
  cases j with
  | false => rwa [← h.fixed rfl]
  | true => exact (g s c ⟨_,_,_,h,e⟩).elim

theorem View.reflect (h : View R a n j p u) (f : View R a n k q w)
    (t : Atom a) (g : Safe R a) (e : p ≈β q) : u ≈β w := by
  induction h generalizing k q w with
  | base b => exact f.constant g b e
  | localName i =>
    cases f with
    | base => exact e
    | localName => exact e
    | token => exact (Reuse.closedVar t.closed t.rigid e.symm).elim
    | app r => exact (Reuse.appVar r e.symm).elim
    | abs => exact (rigidVar i _ e).elim
  | token i =>
    cases f with
    | base b => exact (g _ b ⟨_,_,_,.token i,e.symm⟩).elim
    | localName => exact (Reuse.closedVar t.closed t.rigid e).elim
    | token => exact .refl _
    | app r => exact (t.apart r e).elim
    | abs => exact (t.rigid _ e).elim
  | app r b d l v =>
    cases f with
    | base h => exact ((View.app r b d).constant g h e.symm).symm
    | localName => exact (Reuse.appVar r e).elim
    | token => exact (t.apart r e.symm).elim
    | abs => exact (rigidApp r _ _ e).elim
    | app r' f a =>
      obtain ⟨x,y⟩ := cancel r r' e
      exact (l f x).app (v a y)
  | abs b ih =>
    cases f with
    | base h => exact ((View.abs b).constant g h e.symm).symm
    | localName => exact (rigidVar _ _ e.symm).elim
    | token => exact (t.rigid _ e.symm).elim
    | app r => exact (rigidApp r _ _ e.symm).elim
    | abs f => exact (ih f ((wrap_iff 1 _ _).mp e)).abs

end FrontierResearch.Hierarchy.Stock
