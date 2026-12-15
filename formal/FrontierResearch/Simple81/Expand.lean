import FrontierResearch.Simple81.Meaning

/-! The d-place expansion λv₁ … v_d. t v₁ … v_d, without η-conversion. -/
namespace FrontierResearch.Simple81
open T Trace Plotkin
local infixl:72 " ⬝ " => T.ap

def expand : Nat → T → T
  | 0,t => t
  | d+1,t => lam (expand d (wk t ⬝ v 0))

theorem subExpand (s d t) : sub s (expand d t) = expand d (sub s t) := by
  induction d generalizing s t with
  | zero => rfl
  | succ d ih => rw [expand,sub,ih,sub,throughWk]; rfl

theorem renExpand (r d t) : ren r (expand d t) = expand d (ren r t) := by
  rw [asRen,subExpand,← asRen]

theorem expandCongr {x y} (h : x ≈β y) (d) : expand d x ≈β expand d y := by
  induction d generalizing x y with
  | zero => exact h
  | succ d ih => exact (ih ((h.map wk (fun j => j.rename _)).app (.refl _))).abs

/-- The two fields for one more binder. In the raw field, supply W(r)
and project. In the function field unfold W and apply the new λ. -/
theorem bindBox (d z) :
    bindTerm (box (expand d (wk z ⬝ raw (v 0)))) ≈β box (expand (d+1) z) := by
  refine Conv.trans ?_ (unfoldBox _).symm
  apply pairCongr
  · refine Conv.abs ?_
    rw [subBox,subExpand,sub,supplyWk]
    exact (rawBox _).trans (expandCongr ((Conv.refl _).app (rawBox _)) _)
  · refine Conv.abs (boxCongr ?_)
    simp only [expand,ren,renExpand,upWk]
    apply Conv.symm
    apply Conv.trans (beta ..)
    rw [subExpand,sub,dropWk]
    exact .refl _

theorem trExpand {s t z} (h : sub s (tr t) ≈β box z) (d) :
    sub s (tr (expand d t)) ≈β box (expand d z) := by
  induction d generalizing s t z with
  | zero => exact h
  | succ d ih =>
    have step : sub (ext s) (tr (wk t ⬝ v 0)) ≈β box (wk z ⬝ raw (v 0)) := by
      rw [tr,subCall,trRen,throughWk]
      have a := h.map wk (fun j => j.rename _)
      exact (callCongr a (.refl _)).trans (callBox ..)
    have j := ih step
    rw [expand,tr,subBind]
    exact (pairCongr (((j.inst _).app (.refl _)).abs) j.abs).trans (bindBox ..)

theorem codeExpand (i d) : code i (expand d (v i)) ≈β box (expand d loop) := by
  apply trExpand
  simp only [tr,sub,if_true]
  exact .refl _

theorem expandVar (d i n) (h : i < n) :
    Scope n (expand d (v i)) ∧ Normal (expand d (v i)) := by
  suffices ∀ t n, Scope n t → Neutral t → Scope n (expand d t) ∧ Normal (expand d t)
    from this _ _ h ⟨by simp [Head],trivial⟩
  induction d with
  | zero => exact fun t n a j => ⟨a,j.2⟩
  | succ d ih =>
    intro t m a j
    have b := scopeRen (r:=Nat.succ) (m:=m+1) a (fun _ e => Nat.succ_lt_succ e)
    have u : Neutral (wk t) := ⟨renHead j.1 _,renNormal j.2 _⟩
    exact ih (wk t ⬝ v 0) (m+1) ⟨b,Nat.zero_lt_succ _⟩
      ⟨by simp [Head],u.1,u.2,trivial⟩

end FrontierResearch.Simple81
