import FrontierResearch.Hierarchy.PointContextProof

/-! The distinguished free variable only occurs as the operator
in an application. Allowing the variable itself as well gives a
hereditary region. -/
namespace FrontierResearch.Hierarchy.ContextTest
open T
local infixl:72 " ⬝ " => T.ap

def Applied (n : Nat) : T → Prop
  | v i => i ≠ n
  | lam t => Applied (n+1) t
  | ap p q => (p = v n ∨ Applied n p) ∧ Applied n q

def Part (n : Nat) (p : T) := p = v n ∨ Applied n p

variable {n m : Nat} {p q r : T}

theorem Applied.rename (h : Applied n p) {f : Nat → Nat}
    (e : ∀ i, i ≠ n → f i ≠ f n) : Applied (f n) (ren f p) := by
  induction p generalizing n f with
  | v i => exact e i h
  | ap a b l r =>
    refine ⟨?_,r h.2 e⟩
    rcases h.1 with rfl | d
    · exact .inl rfl
    · exact .inr (l d e)
  | lam _ ih =>
    apply ih (n:=n+1) (f:=up f) h
    intro i g
    cases i with
    | zero => exact Nat.zero_ne_add_one _
    | succ i =>
      exact fun c => e i (fun u => g (congrArg Nat.succ u)) (Nat.succ.inj c)

theorem Applied.inst (h : Applied n p) {σ : Env}
    (e : σ n = v m) (a : ∀ i, i ≠ n → Applied m (σ i)) : Applied m (sub σ p) := by
  induction p generalizing n m σ with
  | v i => exact a i h
  | ap f b l r =>
    refine ⟨?_,r h.2 e a⟩
    rcases h.1 with rfl | d
    · exact .inl e
    · exact .inr (l d e a)
  | lam _ ih =>
    apply ih (n:=n+1) (σ:=ext σ) (m:=m+1) h (by simp [ext,e])
    intro i g
    cases i with
    | zero => exact Nat.zero_ne_add_one _
    | succ i =>
      exact (a i (fun u => g (congrArg Nat.succ u))).rename (f:=Nat.succ)
        (fun _ w j => w (Nat.succ.inj j))

theorem Applied.step (h : Applied n p) (e : Par p q) : Applied n q := by
  induction e generalizing n with
  | var => exact h
  | app a _ l r =>
    refine ⟨?_,r h.2⟩
    rcases h.1 with y | z
    · subst y; cases a; exact .inl rfl
    · exact .inr (l z)
  | abs _ ih => exact ih h
  | beta _ _ l r =>
    have b := l (n:=n+1) (Or.resolve_left h.1 (by simp))
    apply b.inst (by rfl)
    intro i g
    cases i with
    | zero => exact r h.2
    | succ => exact fun d => g (congrArg Nat.succ d)

def appliedRegion : Region where
  ok := Part
  args := by
    rintro n p q (h|h)
    · contradiction
    · exact ⟨h.1,.inr h.2⟩
  body := by
    rintro n p (h|h)
    · contradiction
    · exact .inr h
  stable := by
    rintro n p q (rfl|h) e
    · cases e; exact .inl rfl
    · exact .inr (h.step e)

end FrontierResearch.Hierarchy.ContextTest
