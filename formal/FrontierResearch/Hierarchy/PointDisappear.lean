import FrontierResearch.Hierarchy.PointSpread

/-! Does a term have a beta-equivalent representative in some
smaller scope? This particular property is invariant under beta-eta.
Equality of two arbitrary terms is still tested by beta alone. -/
namespace FrontierResearch.Hierarchy.Erasure
open T Rows Trace Plotkin
local infixl:72 " ⬝ " => T.ap

def Within (n : Nat) (p : T) := ∃ u, p ≈β u ∧ Scope n u

variable {n i : Nat} {p q r s : T}

theorem scopeEta (n p) : Scope n (eta p) ↔ Scope n p := by
  constructor
  · intro h
    have e : Scope (n+1) (wk p) := h.1
    rw [← dropWk ident p]
    apply scopeSub e
    intro i a
    cases i with
    | zero => simp [one,ident]
    | succ i => exact Nat.lt_of_succ_lt_succ a
  · intro h
    exact ⟨scopeRen h (fun _ j => Nat.succ_lt_succ j),Nat.zero_lt_succ _⟩

theorem Spread.scope (h : Spread p q) (n) : Scope n p ↔ Scope n q := by
  induction h generalizing n with
  | name => exact Iff.rfl
  | app _ _ l r => exact and_congr (l n) (r n)
  | abs _ ih => exact ih (n+1)
  | pad _ ih => exact (ih n).trans (scopeEta _ _).symm

theorem Spread.stages (h : Spread p q) (g : Run i p r) : ∃ s, q ≈β s ∧ Spread r s := by
  induction g generalizing q with
  | nil => exact ⟨_,.refl _,h⟩
  | step a _ ih =>
    obtain ⟨_,u,w⟩ := h.forward a
    obtain ⟨_,k,l⟩ := ih w
    exact ⟨_,u.trans k,l⟩

theorem Spread.undo (h : Spread p q) (g : Run i q r) : ∃ s, p ≈β s ∧ Spread s r := by
  induction g generalizing p with
  | nil => exact ⟨_,.refl _,h⟩
  | step a _ ih =>
    obtain ⟨_,u,w⟩ := h.back a
    obtain ⟨_,k,l⟩ := ih w
    exact ⟨_,u.trans k,l⟩

theorem Spread.within (h : Spread p q) (n) : Within n p ↔ Within n q := by
  constructor
  · rintro ⟨_,⟨_,_,_,a,b⟩,f⟩
    obtain ⟨_,u,w⟩ := h.stages a
    exact ⟨_,u,(w.scope n).mp (Interpolate.runScope f b)⟩
  · rintro ⟨_,⟨_,_,_,a,b⟩,f⟩
    obtain ⟨_,u,w⟩ := h.undo a
    exact ⟨_,u,(w.scope n).mpr (Interpolate.runScope f b)⟩

theorem convWithin (e : p ≈β q) (n) : Within n p ↔ Within n q :=
  ⟨fun ⟨_,a,b⟩ => ⟨_,e.symm.trans a,b⟩,fun ⟨_,a,b⟩ => ⟨_,e.trans a,b⟩⟩

theorem inside (h : BetaEta.Eqv p q) (n) (C : T → T)
    (a : ∀ {x y}, Spread x y → Spread (C x) (C y))
    (b : ∀ {x y}, x ≈β y → C x ≈β C y) : Within n (C p) ↔ Within n (C q) := by
  induction h generalizing C with
  | beta e => exact convWithin (b e) n
  | eta x => exact ((a (.pad (.same x))).within n).symm
  | app _ _ l r =>
    refine (l (fun x => C (x ⬝ _)) (fun f => a (.app f (.same _)))
      (fun f => b (f.app (.refl _)))).trans ?_
    exact r (fun x => C (_ ⬝ x)) (fun f => a (.app (.same _) f))
      (fun f => b ((Conv.refl _).app f))
  | abs _ ih => exact ih (fun x => C (lam x)) (fun f => a (.abs f)) (fun f => b (.abs f))
  | symm _ ih => exact (ih C a b).symm
  | trans _ _ l r => exact (l C a b).trans (r C a b)

theorem changeSyntax (h : BetaEta.Eqv p q) (n) : Within n p ↔ Within n q :=
  inside h n id (fun f => f) (fun f => f)

end FrontierResearch.Hierarchy.Erasure
