import FrontierResearch.Hierarchy.PointPacket

/-! A sufficient condition for reflecting equality through z := x x.
The exclusion need only hold on restored syntax. -/
namespace FrontierResearch.Hierarchy.Diagonal
open T Budget Interpolate
local infixl:72 " ⬝ " => T.ap

def Clear (n : Nat) : T → Prop
  | v _ => True
  | lam b => Clear (n+1) b
  | ap p q => Clear n p ∧ Clear n q ∧ (p = v n → q ≠ v n)

def undo (n : Nat) : T → T
  | v i => v i
  | lam b => lam (undo (n+1) b)
  | ap p q => if p = v n ∧ q = v n then v (n+1) else undo n p ⬝ undo n q

variable {n : Nat} {p q : T} {P : T → Prop}

theorem Clear.app (c : Clear n p) (d : Clear n q) (h : p ≠ v n) : Clear n (p ⬝ q) :=
  ⟨c,d,fun e => (h e).elim⟩

theorem Clear.arg (c : Clear n p) (d : Clear n q) (h : q ≠ v n) : Clear n (p ⬝ q) :=
  ⟨c,d,fun _ => h⟩

theorem ofScope (a : Scope n p) : Clear n p := by
  induction p generalizing n with
  | v => trivial
  | lam _ h => exact h a
  | ap f x l r =>
    apply (l a.1).app (r a.2)
    intro e
    subst f
    exact Nat.lt_irrefl n a.1

theorem closed (a : Closed p) : Clear n p := ofScope (Plotkin.bigger a _)

theorem leftInv (a : Clear n p) : undo n (sub (pack n) p) = p := by
  induction p generalizing n with
  | v i =>
    by_cases e : i = n+1 <;> simp [pack,put,e,undo]
  | lam _ ih => rw [sub,under,undo,ih a]
  | ap f x l r =>
    rw [sub,undo,if_neg,l a.1,r a.2.1]
    rintro ⟨g,h⟩
    exact a.2.2 (varImage g) (varImage h)

def Via (P : T → Prop) (p t : T) := ∃ u, P u ∧ p ≈β u ∧ sub (pack 0) u = t

theorem complete (a : Completes P) (p) : Completes (Via P p) := by
  rintro _ _ ⟨_,g,e,rfl⟩ b
  obtain ⟨_,s,rfl⟩ := liftStep (Budget.unrestricted b)
  obtain ⟨_,l,k⟩ := a g s.par
  exact ⟨_,l.inst _,_,k,e.trans (s.par.conv.trans l.conv),rfl⟩

theorem keep (a : Kept P) (p) : Kept (Via P p) := by
  rintro _ _ ⟨_,g,e,rfl⟩ b
  obtain ⟨_,s,rfl⟩ := liftStep b
  exact ⟨_,a g s,e.trans s.par.conv,rfl⟩

theorem reflect (a : Completes P) (b : Kept P) (d : ∀ t, P t → Clear 0 t)
    (h : P p) (i : P q) (e : sub (pack 0) p ≈β sub (pack 0) q) : p ≈β q := by
  obtain ⟨_,⟨u,c,l,rfl⟩,⟨t,f,r,g⟩⟩ :=
    projectEqual (complete a p) (complete a q) (keep b p) (keep b q)
      ⟨p,h,.refl _,rfl⟩ ⟨q,i,.refl _,rfl⟩ e
  have j := congrArg (undo 0) g
  rw [leftInv (d t f),leftInv (d u c)] at j
  exact l.trans (j ▸ r.symm)

end FrontierResearch.Hierarchy.Diagonal
