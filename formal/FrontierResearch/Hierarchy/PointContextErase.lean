import FrontierResearch.Hierarchy.PointContextGuard
import FrontierResearch.Hierarchy.PointSeeds
import FrontierResearch.Hierarchy.PointDisappear

/-! An erasure certificate for the applied-name criterion. If the
operator d is rigid, a payload d h cannot survive intact in the
region, as its final h is an operand. -/
namespace FrontierResearch.Hierarchy.ContextTest
open T Rows Trace Seeds Erasure
local infixl:72 " ⬝ " => T.ap

def Block (n : Nat) (p : T) := ∃ d, Rigid d ∧ p = d ⬝ v n
def Above (k n : Nat) (σ : Env) := ∀ i, k ≤ i → Block n (σ i)

variable {n k m : Nat} {p q d r s t : T} {σ τ : Env} {A : Laws}

theorem Block.step (h : Block n p) (e : Par p q) : Block n q := by
  obtain ⟨d,g,rfl⟩ := h
  cases e with
  | app a b =>
    cases b
    exact ⟨_,fun u f => g u (a.conv.trans f),rfl⟩
  | beta => exact (g _ (.refl _)).elim

theorem Block.excludes (h : Block n p) (e : Run m p q) : ¬Part n q := by
  have j : Block n q := by
    induction e with
    | nil => exact h
    | step a _ ih => exact ih (h.step a)
  obtain ⟨d,_,rfl⟩ := j
  rintro (g|g)
  · contradiction
  · exact g.2 rfl

theorem Above.more (h : Above k n σ) : Above (k+1) (n+1) (ext σ) := by
  intro i g
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨d,a,b⟩ := h i (Nat.le_of_succ_le_succ g)
    exact ⟨_,Windowed.wkHard a,congrArg (ren Nat.succ) b⟩

theorem smaller (a : Fill σ p q) (h : Above k n σ) (e : Part n q) : Scope k p := by
  induction a generalizing n k with
  | slot b => exact Nat.lt_of_not_ge (fun w => (h _ w).excludes b e)
  | app _ _ l r =>
    have j := appliedRegion.args e
    exact ⟨l h j.1,r h j.2⟩
  | abs _ ih => exact ih h.more (appliedRegion.body e)

theorem Region.run {G : Region} (e : G.ok n p) (z : Run m p q) : G.ok n q := by
  induction z with
  | nil => exact e
  | step a _ ih => exact ih (G.stable e a)

theorem disappears (u : Hard σ) (h : Above k n σ)
    (e : Hits appliedRegion n (sub σ p)) : Within k p := by
  obtain ⟨_,⟨_,_,_,a,b⟩,g⟩ := e
  obtain ⟨_,j,w⟩ := Seeds.liftRun u a
  exact ⟨_,j.conv,smaller w h (Region.run g b)⟩

theorem refill (h : Within k p) (e : ∀ i, i < k → σ i = τ i) :
    sub σ p ≈β sub τ p := by
  obtain ⟨_,a,b⟩ := h
  have j := a.inst σ
  rw [agree b e] at j
  exact j.trans (a.inst τ).symm

/-- Apart from the high variables that stand for blocked payloads,
the two fillings coincide. Only the unfilled comparison uses eta. -/
def Witness (n : Nat) (p q : T) :=
  ∃ k, ∃ σ τ : Env, ∃ r s, Hard σ ∧ Above k n σ ∧ (∀ i, i < k → σ i = τ i) ∧
    p ≈β sub σ r ∧ q ≈β sub σ s ∧ BetaEta.Eqv r s ∧ sub τ r ≈β sub τ s

theorem Witness.sound (h : Witness n p q) (g : Hits appliedRegion n p) : p ≈β q := by
  obtain ⟨k,σ,τ,r,s,u,b,e,a,c,l,f⟩ := h
  obtain ⟨_,i,j⟩ := g
  have x := disappears (p:=r) u b ⟨_,a.symm.trans i,j⟩
  have y := (changeSyntax l k).mp x
  exact a.trans ((refill x e).trans (f.trans ((refill y e).symm.trans c.symm)))

/-- A partial application can leave a common prefix of lambdas. -/
inductive Covered : Nat → T → T → Prop where
  | known {n : Nat} {p q : T} : p ≈β q → Covered n p q
  | full {n : Nat} {p q : T} : Witness n p q → Covered n p q
  | bind {n : Nat} {p q r s : T} : p ≈β lam r → q ≈β lam s → Covered (n+1) r s → Covered n p q

theorem Covered.sound (h : Covered n p q) (g : Hits appliedRegion n p) : p ≈β q := by
  induction h with
  | known e => exact e
  | full e => exact e.sound g
  | bind a b _ ih =>
    obtain ⟨_,e,j⟩ := g
    obtain ⟨_,_,_,u,v'⟩ := a.symm.trans e
    obtain ⟨_,rfl,r⟩ := peelLam u
    have w := ih ⟨_,r.conv,appliedRegion.body (Region.run j v')⟩
    exact a.trans (w.abs.trans b.symm)

theorem checked (h : ∀ {i u v}, Use A i u v → Covered i u v) :
    Check appliedRegion A := fun j g => (h j).sound g

theorem freeUsing (h : ∀ {i u v}, Use A i u v → Covered i u v)
    (a : Applied n t) (e : Deriv A n (putAll (v n ⬝ t) p) (putAll (v n ⬝ t) q)) (x) :
    putAll x p ≈β putAll x q :=
  free (checked h) a e x

end FrontierResearch.Hierarchy.ContextTest
