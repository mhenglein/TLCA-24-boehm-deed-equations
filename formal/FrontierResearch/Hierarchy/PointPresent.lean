import FrontierResearch.Hierarchy.PointSeeds

/-! Preservation of all context equations at a rigid family reduces
to preserving the presentations of each single member. -/
namespace FrontierResearch.Hierarchy.Seeds
open T Rows Trace Universal Observe
local infixl:72 " ⬝ " => T.ap

def Present (σ τ : Env) := ∀ i p, σ i ≈β sub σ p → τ i ≈β sub τ p
def Transfer (σ τ : Env) := ∀ p q, sub σ p ≈β sub σ q → sub τ p ≈β sub τ q

variable {p q t : T} {σ τ : Env}

theorem Fill.occurrence (h : Fill σ p q) {i j} (a : Occurs i p) (e : σ i = v j) :
    Occurs j q := by
  induction h generalizing i j with
  | slot b =>
    obtain rfl : i = _ := a
    rw [e] at b
    rw [nameRun b]
    rfl
  | app _ _ l r => exact Or.imp (fun u => l u e) (fun u => r u e) a
  | abs _ ih => exact ih (i:=i+1) (j:=j+1) a (by rw [ext,e,ren])

theorem Fill.atZero (h : Fill (ext σ) p (v 0)) : p = v 0 := by
  cases h with
  | @slot _ i k _ b =>
    cases i with
    | zero => rfl
    | succ i =>
      obtain ⟨u,_,e⟩ := backRen (p:=σ i) (r:=Nat.succ) b
      exact (absent.mpr ⟨_,e⟩ rfl).elim

theorem Fill.atWeak (h : Fill (ext σ) p (wk q)) : ∃ t, p = wk t := by
  apply absent.mp
  intro e
  exact absent.mpr ⟨q,rfl⟩ (h.occurrence (i:=0) (j:=0) e rfl)

theorem lower {p q} (e : wk p ≈β wk q) : p ≈β q := by
  have h := e.inst (one (v 0))
  rwa [dropWk,dropWk] at h

/-- No surrounding local can occur in the residual presentation of
an earlier packet. Reduce both sides first to discard unused locals. -/
theorem Present.more (a : Present σ τ) (c : Hard σ) : Present (ext σ) (ext τ) := by
  intro i p e
  obtain ⟨_,_,u,j,k⟩ := e
  obtain ⟨t,l,b⟩ := liftRun c.more k
  apply Conv.trans _ (l.inst (ext τ)).conv.symm
  cases i with
  | zero =>
    rw [nameRun j] at b
    rw [b.atZero]
    exact .refl _
  | succ i =>
    obtain ⟨w,_,rfl⟩ := backRen (p:=σ i) (r:=Nat.succ) j
    obtain ⟨s,rfl⟩ := b.atWeak
    have d := j.conv.trans b.value.symm
    rw [throughWk] at d ⊢
    exact (a _ _ (lower d)).map wk fun g => g.rename _

theorem Fill.ofSlot (h : Fill σ p t) {i n} (e : Run n (σ i) t) (a : Present σ τ) :
    sub τ p ≈β τ i :=
  (a _ _ (e.conv.trans h.value.symm)).symm

theorem Fill.compare (h : Fill σ p t) (k : Fill σ q t) (a : Present σ τ) (c : Hard σ) :
    sub τ p ≈β sub τ q := by
  induction h generalizing q τ with
  | slot j => exact a _ _ (j.conv.trans k.value.symm)
  | app f x l r =>
    cases k with
    | slot j => exact (Fill.app f x).ofSlot j a
    | app u v => exact (l u a c).app (r v a c)
  | abs b ih =>
    cases k with
    | slot j => exact (Fill.abs b).ofSlot j a
    | abs u => exact (ih u (a.more c) c.more).abs

theorem transferIff (c : Hard σ) (τ) : Transfer σ τ ↔ Present σ τ := by
  refine ⟨fun h i p => h (v i) p,?_⟩
  intro a p q e
  obtain ⟨_,_,_,l,r⟩ := e
  obtain ⟨_,u,b⟩ := liftRun c l
  obtain ⟨_,w,d⟩ := liftRun c r
  exact (u.inst τ).conv.trans ((b.compare d a c).trans (w.inst τ).conv.symm)

end FrontierResearch.Hierarchy.Seeds
