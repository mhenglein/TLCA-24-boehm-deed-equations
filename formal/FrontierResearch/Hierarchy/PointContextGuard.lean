import FrontierResearch.Hierarchy.PointAppliedName

/-! One applied instance suffices. If h is used only at the head
of h w in the two endpoints, replace h by a constant function
after recovering beta equality. The assumptions need only pass
the context criterion at the fixed name. -/
namespace FrontierResearch.Hierarchy.ContextTest
open T
local infixl:72 " ⬝ " => T.ap

def putAll (t p : T) := sub (fun _ => t) p

variable {A : Laws} {n : Nat} {p q t w : T}

theorem putApplied (h : Applied n t) (p) : Applied n (putAll t p) := by
  have u : ∀ (p : T) (σ : Env) (n), (∀ i, Applied n (σ i)) → Applied n (sub σ p) := by
    intro a
    induction a with
    | v i => exact fun _ _ e => e i
    | ap a b l r =>
      intro σ m e
      exact ⟨.inr (l σ m e),r σ m e⟩
    | lam _ ih =>
      intro σ m e
      apply ih (ext σ) (m+1)
      intro i
      cases i with
      | zero => exact Nat.zero_ne_add_one _
      | succ i => exact (e i).rename (f:=Nat.succ) (fun _ k b => k (Nat.succ.inj b))
  exact u _ _ n (fun _ => h)

def replaceHead (x : T) : Env := fun _ => lam (ren Nat.succ x)

theorem recover (n w p x) :
    sub (replaceHead x) (putAll (v n ⬝ w) p) ≈β putAll x p := by
  rw [putAll,subSub,putAll]
  apply Par.conv
  apply (idle p).inst
  intro i
  have e := Par.beta (idle (ren Nat.succ x)) (idle (sub (replaceHead x) w))
  have d : (fun i => one (sub (replaceHead x) w) (Nat.succ i)) = v := rfl
  rw [subRen,d,subId] at e
  exact e

/-- The list of assumptions need not mention either endpoint.
Taking w to be the identity gives the application-induction instance. -/
theorem free (c : Check appliedRegion A) (a : Applied n w)
    (d : Deriv A n (putAll (v n ⬝ w) p) (putAll (v n ⬝ w) q)) (x : T) :
    putAll x p ≈β putAll x q := by
  have g : Applied n (v n ⬝ w) := ⟨.inl rfl,a⟩
  have j := preserve c d ⟨_,.refl _,.inr (putApplied g p)⟩
  exact (recover n w p x).symm.trans ((j.inst _).trans (recover n w q x))

end FrontierResearch.Hierarchy.ContextTest
