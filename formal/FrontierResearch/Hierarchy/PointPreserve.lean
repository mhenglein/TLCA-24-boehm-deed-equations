import FrontierResearch.Hierarchy.PointPending

/-! An opening at a marked lambda reads as application. If this
happens at a pending final argument, the obligation is inherited
from the body. Ordinary lambdas already fulfill that obligation. -/
namespace FrontierResearch.Hierarchy.FinalSlot
open T Rows Trace Plotkin
local infixl:72 " ⬝ " => T.ap

variable {b : Bool} {n i : Nat} {p q r s : T}

theorem Link.opening (h : Read n (lam p) q) (j : Read n r s) :
    Read n (sub (one r) p) (q ⬝ s) ∧ Pending n (sub (one r) p) q := by
  unfold Read at h
  generalize e : lam p = a at h
  generalize f : false = b at h
  induction h generalizing p r s with
  | abs g _ =>
    cases e
    exact ⟨.eqv (g.beta j) (Par.beta (idle _) (idle _)).conv.symm,.ready⟩
  | pad g k _ _ =>
    cases e
    have l := g.beta j
    have t := k.beta j
    rw [sub,dropWk,sub,one] at l
    rw [dropWk] at t
    exact ⟨l,t⟩
  | eqv _ a ih =>
    obtain ⟨g,k⟩ := ih j e f
    exact ⟨g.eqv (a.app (.refl _)),k.eqv a⟩
  | name | mark | app => cases e
  | ready | under | drop | last => cases f

theorem Link.step (h : Link b n p q) (f : Par p r) : Link b n r q := by
  induction h generalizing r with
  | name hi => cases f; exact .name hi
  | mark => cases f; exact .mark
  | abs _ ih => cases f with | abs j => exact .abs (ih j)
  | app _ _ l r =>
    cases f with
    | app a b => exact .app (l a) (r b)
    | beta a b => exact ((l (.abs a)).opening (r b)).1
  | pad _ _ l r => cases f with | abs j => exact .pad (l j) (r j)
  | eqv _ e ih => exact .eqv (ih f) e
  | ready => exact .ready
  | under _ ih => cases f with | abs j => exact .under (ih j)
  | drop _ ih => exact .drop (ih f)
  | last _ _ l r =>
    cases f with
    | app a b =>
      cases b with
      | app g u =>
        cases g
        exact .last (l a) (r u)
    | beta a b =>
      cases b with
      | app g u =>
        cases g
        exact ((l (.abs a)).opening (.app .mark (r u))).2

theorem Link.run (h : Link b n p q) (f : Run i p r) : Link b n r q := by
  induction f with
  | nil => exact h
  | step e _ ih => exact ih (h.step e)

def Exposes (q : T) := ∃ a, q ≈β lam a

theorem lower (f : Exposes (wk q)) : Exposes q := by
  obtain ⟨_,a⟩ := f
  have e := a.inst (one ident)
  rw [dropWk] at e
  exact ⟨_,e⟩

def Verdict (b : Bool) (p q : T) := if b then Exposes q else p ≈β q

theorem Link.clear (h : Link b n p q) (g : Scope n p) : Verdict b p q := by
  induction h with
  | name => exact Conv.refl _
  | mark => exact (Nat.lt_irrefl _ g).elim
  | abs _ ih => exact Conv.abs (ih g)
  | app _ _ l r => exact Conv.app (l g.1) (r g.2)
  | @pad _ _ q _ _ l r =>
    obtain ⟨t,e⟩ := lower (q:=q) (r g)
    have a : q ≈β eta q := e.trans ((etaLam _).symm.trans (etaCongr e.symm))
    exact (Conv.abs (l g)).trans a.symm
  | @eqv b _ _ _ _ _ e ih =>
    cases b with
    | false => exact Conv.trans (ih g) e
    | true =>
      obtain ⟨t,h⟩ := show Exposes _ from ih g
      exact ⟨t,e.symm.trans h⟩
  | ready => exact ⟨_,.refl _⟩
  | under _ ih => exact lower (ih g)
  | @drop _ _ q _ _ ih =>
    obtain ⟨t,h⟩ := show Exposes _ from ih g
    apply Classical.byContradiction
    intro l
    have z : Rigid q := fun t e => l ⟨t,e⟩
    exact rigidApp z _ t h
  | last => exact (Nat.lt_irrefl _ g.2.1).elim

/-- Conversion to a term within the local scope forces equality
with every reading of the initial expression. -/
theorem Link.erase (h : Read n p q) (e : p ≈β r) (g : Scope n r) : p ≈β q := by
  obtain ⟨_,_,_,a,b⟩ := e
  exact a.conv.trans ((h.run a).clear (Interpolate.runScope g b))

end FrontierResearch.Hierarchy.FinalSlot
