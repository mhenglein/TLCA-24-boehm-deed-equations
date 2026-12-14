import FrontierResearch.Hierarchy.PointContextStep

/-! A context criterion for a hereditary, reduction-stable predicate.
It suffices to test the individual assumptions after extra applications.
A whole proof can also use beta expansion and arbitrary contexts. -/
namespace FrontierResearch.Hierarchy.ContextTest
open T
local infixl:72 " ⬝ " => T.ap

/-- Ordinary equational derivations at the fixed free name n. -/
inductive Deriv (A : Laws) : Nat → T → T → Prop where
  | beta {n p q} : p ≈β q → Deriv A n p q
  | given {n p q} : A p q → Deriv A n (atName n p) (atName n q)
  | app {n p q r s} : Deriv A n p q → Deriv A n r s → Deriv A n (p ⬝ r) (q ⬝ s)
  | abs {n p q} : Deriv A (n+1) p q → Deriv A n (lam p) (lam q)
  | symm {n p q} : Deriv A n p q → Deriv A n q p
  | trans {n p q r} : Deriv A n p q → Deriv A n q r → Deriv A n p r

inductive Path (A : Laws) : Nat → T → T → Prop where
  | edge {n p q} : Follow A n p q → Follow A n q p → Path A n p q
  | cat {n p q r} : Path A n p q → Path A n q r → Path A n p r

structure Region where
  ok : Nat → T → Prop
  args : ∀ {n p q}, ok n (p ⬝ q) → ok n p ∧ ok n q
  body : ∀ {n p}, ok n (lam p) → ok (n+1) p
  stable : ∀ {n p q}, ok n p → Par p q → ok n q

def Hits (G : Region) (n : Nat) (p : T) := ∃ t, p ≈β t ∧ G.ok n t
def Check (G : Region) (A : Laws) :=
  ∀ {n p q}, Use A n p q → Hits G n p → p ≈β q

variable {A : Laws} {n m : Nat} {p q r s t : T} {G : Region}

theorem Path.map (h : Path A n p q) (f : T → T)
    (e : ∀ {x y}, Follow A n x y → Follow A m (f x) (f y)) :
    Path A m (f p) (f q) := by
  induction h with
  | edge a b => exact .edge (e a) (e b)
  | cat _ _ l r => exact .cat l r

theorem Path.flip (h : Path A n p q) : Path A n q p := by
  induction h with
  | edge a b => exact .edge b a
  | cat _ _ l r => exact .cat r l

theorem Deriv.path (h : Deriv A n p q) : Path A n p q := by
  induction h with
  | beta e => exact .edge (.conv (.same _ _ _) e) (.conv (.same _ _ _) e.symm)
  | given e =>
    exact .edge (.law (.same _ _ _) (.base (.inl e))) (.law (.same _ _ _) (.base (.inr e)))
  | app _ _ l r =>
    exact .cat (l.map (· ⬝ _) (fun g => .app g (.same _ _ _)))
      (r.map (_ ⬝ ·) (fun g => .app (.same _ _ _) g))
  | abs _ ih => exact ih.map lam Follow.abs
  | symm _ ih => exact ih.flip
  | trans _ _ l r => exact .cat l r

theorem Follow.inside (c : Check G A) (h : Follow A n p q) (e : G.ok n p) : p ≈β q := by
  induction h with
  | name => exact .refl _
  | app _ _ l r => exact (l (G.args e).1).app (r (G.args e).2)
  | abs _ ih => exact (ih (G.body e)).abs
  | conv _ a ih => exact (ih e).trans a
  | law _ a ih =>
    have j := ih e
    exact j.trans (c a ⟨_,j.symm,e⟩)

theorem Follow.preserve (c : Check G A) (h : Follow A n p q) (e : Hits G n p) :
    p ≈β q := by
  obtain ⟨_,⟨_,_,t,a,b⟩,u⟩ := e
  have v : G.ok n t := by
    clear a
    induction b with
    | nil => exact u
    | step j _ ih => exact ih (G.stable u j)
  exact a.conv.trans ((h.run a).inside c v)

/-- Local checks on all applied equations imply preservation on all
derivations starting at a term with a representative in the region. -/
theorem preserve (c : Check G A) (h : Deriv A n p q) (e : Hits G n p) : p ≈β q := by
  have d := h.path
  clear h
  induction d with
  | edge a _ => exact a.preserve c e
  | cat _ _ l r =>
    have j := l e
    obtain ⟨t,a,b⟩ := e
    exact j.trans (r ⟨_,j.symm.trans a,b⟩)

theorem Use.deriv (h : Use A n p q) : Deriv A n p q := by
  induction h with
  | base e =>
    rcases e with a|b
    · exact .given a
    · exact .symm (.given b)
  | more _ _ ih => exact .app ih (.beta (.refl _))

theorem criterion (G : Region) (A : Laws) :
    Check G A ↔ ∀ {n p q}, Deriv A n p q → Hits G n p → p ≈β q :=
  ⟨fun c _ _ _ d e => preserve c d e, fun c _ _ _ h => c h.deriv⟩

end FrontierResearch.Hierarchy.ContextTest
