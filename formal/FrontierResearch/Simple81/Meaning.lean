import FrontierResearch.Simple81.Reduce

/-! Read the translation of an arbitrary program. Its free names
may include one closed token for a distinguished variable. -/
namespace FrontierResearch.Simple81
open T Trace Plotkin
local infixl:72 " ⬝ " => T.ap

variable {Γ : Ctx} {b p q x y : T} {σ τ : Env}

theorem bindRead (a : Read (enter Γ .obj) (wk b) .obj p x) :
    Read Γ b .obj (bindTerm p) (lam x) := by
  have e : ReadsEnv (enter Γ .obj) (enter Γ .small) (wk b) supply v := by
    intro i; cases i with
    | zero => exact .box (.name _ rfl)
    | succ => exact .name _ rfl
  have j := a.inst e (subId _)
  rw [subId] at j
  exact .pair (.lam (.raw j)) (.fn a) (Rows.etaLam _).symm

theorem etaCall (x y) : eta x ⬝ y ≈β x ⬝ y := by
  apply Conv.trans (beta ..)
  rw [sub,dropWk]
  exact .refl _

/-- Both fields represent the same source abstraction. The extra
λ in the method of a neutral operator disappears on application. -/
theorem trRead (a : ∀ i, Read Γ b .obj (σ i) (τ i)) (p) :
    ∃ x, Read Γ b .obj (sub σ (tr p)) x ∧ x ≈β sub τ p := by
  induction p generalizing Γ b σ τ with
  | v i => exact ⟨_,a i,.refl _⟩
  | ap p q l r =>
    obtain ⟨_,j,c⟩ := l a
    obtain ⟨_,k,d⟩ := r a
    exact ⟨_,.run (.method j) k,(etaCall ..).trans (c.app d)⟩
  | lam p ih =>
    have e : ∀ i, Read (enter Γ .obj) (wk b) .obj (ext σ i) (ext τ i) := by
      intro i; cases i with
      | zero => exact .name _ rfl
      | succ => exact (a _).lift _
    obtain ⟨_,j,c⟩ := ih e
    rw [tr,subBind]
    exact ⟨_,bindRead j,c.abs⟩

def code (i : Nat) (p : T) :=
  sub (fun j => box (if j = i then loop else v j)) (tr p)

theorem codeRead (i p) :
    ∃ x, Read (fun _ => .small) (v i) .obj (code i p) x ∧ x ≈β p := by
  have a : ∀ j, Read (fun _ => .small) (v i) .obj
      (box (if j = i then loop else v j)) (v j) := by
    intro j
    split
    · subst j; exact .box .token
    · exact .box (.name _ rfl)
  simpa only [code,subId] using trRead a p

/-- Reflection needs no normal forms or convergence assumptions on p,q. -/
theorem codeIff (i p q) : code i p ≈β code i q ↔ p ≈β q := by
  refine ⟨?_,fun e => (preserve e).inst _⟩
  intro e
  obtain ⟨_,j,c⟩ := codeRead i p
  obtain ⟨_,k,d⟩ := codeRead i q
  exact c.symm.trans ((j.reflect k e).trans d)

theorem codeApp (i p q) : code i (p ⬝ q) = call (code i p) (code i q) := rfl

theorem codeFixed {x} (hx : Closed x) (i) : code i x = tr x := fixed (trScope hx) _

end FrontierResearch.Simple81
