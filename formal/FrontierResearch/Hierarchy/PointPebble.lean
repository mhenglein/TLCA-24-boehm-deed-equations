import FrontierResearch.Hierarchy.PointTwins
import FrontierResearch.Reuse.Reflection
import FrontierResearch.Recursors

/-! Infinitely many closed rigid terms that cannot be expressed as
applications of rigid terms, including terms with no normal form. -/
namespace FrontierResearch.Hierarchy.Stock
open T Rows Realizers
local infixl:72 " ⬝ " => T.ap

structure Atom (t : T) : Prop where
  closed : Closed t
  rigid : Rigid t
  apart : ∀ {p a}, Rigid p → ¬ t ≈β p ⬝ a

def core := lam (lam (v 1 ⬝ v 1 ⬝ v 0))
def root := core ⬝ core
def stone (i : Nat) := root ⬝ num i

theorem rootClosed : Closed root := by simp [Closed,root,core]
theorem rootStep : Par root (lam (root ⬝ v 0)) := .beta (idle _) (idle _)

inductive Hold : T → T → Prop where
  | start (t) : Hold t (root ⬝ t)
  | mid {b} (t) : Hold (v 0) b → Hold t (lam b ⬝ t)

variable {p q t u : T}

theorem Hold.inst (h : Hold t p) (s) : Hold (sub s t) (sub s p) := by
  induction h generalizing s with
  | start => rw [sub,fixed rootClosed]; exact .start _
  | mid _ _ ih => exact .mid _ (ih (ext s))

theorem Hold.step (h : Hold t p) (e : Par p q) :
    ∃ u, Par t u ∧ Hold u q := by
  induction h generalizing q with
  | start =>
    have nf : Normal core := by simp [core,Head]
    cases e with
    | app f a =>
      refine ⟨_,a,?_⟩
      cases f with
      | app l r => rw [still nf l,still nf r]; exact .start _
      | beta l r =>
        rw [still (show Normal (lam (v 1 ⬝ v 1 ⬝ v 0)) by simp [Head]) l,still nf r]
        exact .mid _ (.start _)
  | mid _ _ ih =>
    cases e with
    | app f a =>
      cases f with
      | abs g =>
        obtain ⟨_,j,k⟩ := ih g
        cases j
        exact ⟨_,a,.mid _ k⟩
    | beta f a =>
      obtain ⟨_,j,k⟩ := ih f
      cases j
      exact ⟨_,a,k.inst (one _)⟩

theorem Hold.path {n} (h : Hold t p) (e : Run n p q) :
    ∃ u, t ≈β u ∧ Hold u q := by
  induction e generalizing t with
  | nil => exact ⟨_,.refl _,h⟩
  | step j _ ih =>
    obtain ⟨_,d,g⟩ := h.step j
    obtain ⟨_,k,a⟩ := ih g
    exact ⟨_,d.conv.trans k,a⟩

theorem rootAtom {t} (c : Closed t) : Atom (root ⬝ t) := by
  refine ⟨⟨rootClosed,c⟩,?_,?_⟩
  · rintro p ⟨_,_,_,j,l⟩
    obtain ⟨_,rfl,_⟩ := peelLam l
    obtain ⟨_,_,h⟩ := (Hold.start _).path j
    cases h
  · rintro p a r ⟨_,_,_,j,l⟩
    obtain ⟨_,_,rfl,k,_⟩ := Rows.peel r l
    obtain ⟨_,_,h⟩ := (Hold.start _).path j
    cases h with
    | start => exact r _ (k.trans rootStep.conv)
    | mid => exact r _ k

theorem rootInj (e : root ⬝ t ≈β root ⬝ u) : t ≈β u := by
  obtain ⟨_,_,_,j,l⟩ := e
  obtain ⟨_,a,h⟩ := (Hold.start _).path j
  obtain ⟨_,b,k⟩ := (Hold.start _).path l
  cases h <;> cases k <;> exact a.trans b.symm

theorem stoneAtom (i) : Atom (stone i) := rootAtom (numClosed _)

theorem stoneInj {i j} (h : stone i ≈β stone j) : i = j :=
  numInj (uniqueNF (numNormal _) (numNormal _) (rootInj h))

end FrontierResearch.Hierarchy.Stock
