import FrontierResearch.Hierarchy.PointLift
import FrontierResearch.BetaEta.Variant

/-! Simulate an ordinary beta step on either side of a finite
expansion. Only the other term may require several steps. -/
namespace FrontierResearch.Hierarchy.Erasure
open T Rows Trace Plotkin
local infixl:72 " ⬝ " => T.ap

inductive Spread : T → T → Prop where
  | name (i) : Spread (v i) (v i)
  | app {p q r s} : Spread p q → Spread r s → Spread (p ⬝ r) (q ⬝ s)
  | abs {p q} : Spread p q → Spread (lam p) (lam q)
  | pad {p q} : Spread p q → Spread p (eta q)

variable {p q r s t u : T}

theorem Spread.same (p) : Spread p p := by
  induction p <;> constructor <;> assumption

theorem Spread.rename (h : Spread p q) (f) : Spread (ren f p) (ren f q) := by
  induction h generalizing f with
  | name => exact .name _
  | app _ _ l r => exact .app (l f) (r f)
  | abs _ ih => exact .abs (ih _)
  | pad _ ih => rw [BetaEta.renEta]; exact .pad (ih _)

theorem Spread.subst (h : Spread p q) {σ τ : Env} (g : ∀ i, Spread (σ i) (τ i)) :
    Spread (sub σ p) (sub τ q) := by
  induction h generalizing σ τ with
  | name i => exact g i
  | app _ _ l r => exact .app (l g) (r g)
  | abs _ ih =>
    apply Spread.abs
    apply ih
    intro i
    cases i with
    | zero => exact .name _
    | succ i => exact (g i).rename _
  | pad _ ih => rw [subEta]; exact .pad (ih g)

theorem Spread.beta (h : Spread p q) (j : Spread r s) :
    Spread (sub (one r) p) (sub (one s) q) := by
  apply h.subst
  intro i
  cases i with
  | zero => exact j
  | succ => exact .name _

theorem Spread.expose (h : Spread (lam p) q) : ∃ t, q ≈β lam t ∧ Spread p t := by
  generalize e : lam p = z at h
  induction h with
  | name | app => cases e
  | abs w _ => cases e; exact ⟨_,.refl _,w⟩
  | pad _ ih =>
    obtain ⟨_,a,b⟩ := ih e
    exact ⟨_,(etaCongr a).trans (etaLam _),b⟩

theorem Spread.forward (h : Spread p q) (a : Par p r) :
    ∃ s, q ≈β s ∧ Spread r s := by
  induction h generalizing r with
  | name => cases a; exact ⟨_,.refl _,.name _⟩
  | abs _ ih =>
    cases a with
    | abs g =>
      obtain ⟨_,b,c⟩ := ih g
      exact ⟨_,b.abs,.abs c⟩
  | app _ _ l r =>
    cases a with
    | app x y =>
      obtain ⟨_,b,c⟩ := l x
      obtain ⟨_,f,g⟩ := r y
      exact ⟨_,b.app f,.app c g⟩
    | beta x y =>
      obtain ⟨_,b,c⟩ := l (.abs x)
      obtain ⟨_,d,k⟩ := c.expose
      obtain ⟨_,f,g⟩ := r y
      exact ⟨_,((b.trans d).app f).trans (Par.beta (idle _) (idle _)).conv,k.beta g⟩
  | pad _ ih =>
    obtain ⟨_,b,c⟩ := ih a
    exact ⟨_,etaCongr b,.pad c⟩

theorem Spread.consume (h : Spread p (lam q)) (k : Spread r s) :
    ∃ t, p ⬝ r ≈β t ∧ Spread t (sub (one s) q) := by
  cases h with
  | abs g => exact ⟨_,(Par.beta (idle _) (idle _)).conv,g.beta k⟩
  | pad g =>
    rw [sub,dropWk,sub,one]
    exact ⟨_,.refl _,.app g k⟩

theorem stepEta (g : Par (eta q) r) : ∃ s, Par q s ∧ (r = eta s ∨ r = s) := by
  cases g with
  | abs h =>
    generalize e : wk q = z at h
    cases h with
    | app a b =>
      cases b
      rw [← e] at a
      obtain ⟨_,j,rfl⟩ := unren a
      exact ⟨_,j,.inl rfl⟩
    | beta a b =>
      cases b
      have w := e ▸ Par.abs a
      obtain ⟨t,j,c⟩ := unren (p:=q) (r:=Nat.succ) w
      refine ⟨_,j,.inr ?_⟩
      cases t with
      | v | ap => contradiction
      | lam t =>
        cases c
        rw [subRen]
        have f : (fun i => one (v 0) (up Nat.succ i)) = v := by
          funext i
          cases i <;> rfl
        rw [f,subId]

theorem Spread.back (h : Spread p q) (a : Par q r) :
    ∃ s, p ≈β s ∧ Spread s r := by
  induction h generalizing r with
  | name => cases a; exact ⟨_,.refl _,.name _⟩
  | abs _ ih =>
    cases a with
    | abs g =>
      obtain ⟨_,b,c⟩ := ih g
      exact ⟨_,b.abs,.abs c⟩
  | app _ _ l r =>
    cases a with
    | app x y =>
      obtain ⟨_,b,c⟩ := l x
      obtain ⟨_,f,g⟩ := r y
      exact ⟨_,b.app f,.app c g⟩
    | beta x y =>
      obtain ⟨_,b,c⟩ := l (.abs x)
      obtain ⟨_,f,g⟩ := r y
      obtain ⟨_,d,k⟩ := c.consume g
      exact ⟨_,(b.app f).trans d,k⟩
  | pad _ ih =>
    obtain ⟨_,j,e⟩ := stepEta a
    obtain ⟨_,b,c⟩ := ih j
    rcases e with rfl | rfl
    · exact ⟨_,b,.pad c⟩
    · exact ⟨_,b,c⟩

end FrontierResearch.Hierarchy.Erasure
