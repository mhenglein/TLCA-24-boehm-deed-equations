import FrontierResearch.Limits
/-! Bracket abstraction, preserving beta equality without an eta rule. -/
namespace FrontierResearch.Basis
open T
local infixl:72 " ⬝ " => T.ap

def combS := lam (lam (lam (v 2 ⬝ v 0 ⬝ (v 1 ⬝ v 0))))

inductive Built : Nat → T → Prop where
  | var : i < n → Built n (v i)
  | app : Built n f → Built n a → Built n (ap f a)
  | I : Built n ident
  | K : Built n konst
  | S : Built n combS

theorem constant (a) : konst ⬝ a ≈β lam (ren Nat.succ a) :=
  (Par.beta (idle _) (idle _)).conv

theorem abstractApp (p q) : combS ⬝ lam p ⬝ lam q ≈β lam (p ⬝ q) := by
  have e (t : T) : ren Nat.succ (lam t) ⬝ v 0 ≈β t := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [subRen]
    have eq : (fun i => one (v 0) (up Nat.succ i)) = v := by
      funext i; cases i <;> rfl
    rw [eq,subId]
    exact .refl _
  have j := full 2 (lam (v 2 ⬝ v 0 ⬝ (v 1 ⬝ v 0))) (push (lam q) (one (lam p)))
  exact j.trans ((e p).app (e q)).abs

theorem abstractBuilt {n p} (h : Built (n+1) p) :
    ∃ q, Built n q ∧ q ≈β lam p := by
  have k {u} (e : Built n u) (g : Closed u) :
      ∃ q, Built n q ∧ q ≈β lam u := by
    have j := constant u
    rw [fixedRen g] at j
    exact ⟨_,.app .K e,j⟩
  generalize d : n+1 = m at h
  induction h with
  | @var i _ hi =>
    cases i with
    | zero => exact ⟨_,.I,.refl _⟩
    | succ i => exact ⟨_,.app .K (.var (i:=i) (by omega)),constant (v i)⟩
  | app _ _ f a =>
    obtain ⟨_,u,j⟩ := f d
    obtain ⟨_,w,l⟩ := a d
    exact ⟨_,.app (.app .S u) w,(((Conv.refl _).app j).app l).trans (abstractApp ..)⟩
  | I => exact k .I (by simp [Closed,ident])
  | K => exact k .K (by simp [Closed,konst])
  | S => exact k .S (by simp [Closed,combS])

theorem complete {n p} (h : Scope n p) : ∃ q, Built n q ∧ q ≈β p := by
  induction p generalizing n with
  | v => exact ⟨_,.var h,.refl _⟩
  | ap _ _ f a =>
    obtain ⟨_,u,j⟩ := f h.1
    obtain ⟨_,w,l⟩ := a h.2
    exact ⟨_,.app u w,j.app l⟩
  | lam _ ih =>
    obtain ⟨_,u,j⟩ := ih h
    obtain ⟨_,w,l⟩ := abstractBuilt u
    exact ⟨_,w,l.trans j.abs⟩

end FrontierResearch.Basis
