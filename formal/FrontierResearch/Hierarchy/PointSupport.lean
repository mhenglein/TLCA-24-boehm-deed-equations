import FrontierResearch.Hierarchy.PointPresent
import FrontierResearch.Labels

/-! A name is essential if it occurs in every reduct. The support of
a rigid substitution uses only essential slots of the given context. -/
namespace FrontierResearch.Hierarchy.Seeds
open T Rows Trace Universal Observe
local infixl:72 " ⬝ " => T.ap

def Essential (i : Nat) (p : T) := ∀ {k q}, Run k p q → Occurs i q

variable {p q t : T} {i j n : Nat} {σ τ : Env}

theorem preSub (e : Occurs i (sub σ p)) : ∃ j, Occurs j p ∧ Occurs i (σ j) := by
  induction p generalizing σ i with
  | v j => exact ⟨j,rfl,e⟩
  | ap _ _ l r =>
    rcases e with h|h
    · obtain ⟨j,b,d⟩ := l h
      exact ⟨_,.inl b,d⟩
    · obtain ⟨j,b,d⟩ := r h
      exact ⟨_,.inr b,d⟩
  | lam _ ih =>
    obtain ⟨j,b,d⟩ := ih (i:=i+1) (σ:=ext σ) e
    cases j with
    | zero => contradiction
    | succ j =>
      obtain ⟨_,u,k⟩ := occPre (r:=Nat.succ) (t:=σ j) d
      exact ⟨j,b,(Nat.succ.inj k).symm ▸ u⟩

theorem prePar (h : Par p q) (e : Occurs i q) : Occurs i p := by
  induction h generalizing i with
  | var => exact e
  | app _ _ l r => exact Or.imp (fun z => l z) (fun z => r z) e
  | abs _ ih => exact ih (i:=i+1) e
  | beta _ _ l r =>
    obtain ⟨j,a,b⟩ := preSub e
    cases j with
    | zero => exact .inr (r b)
    | succ j =>
      obtain rfl : i = j := b
      exact .inl (l a)

theorem preRun (h : Run n p q) (e : Occurs i q) : Occurs i p := by
  induction h with
  | nil => exact e
  | step j _ ih => exact prePar j (ih e)

theorem Essential.congr (h : Essential i p) (e : p ≈β q) : Essential i q := by
  intro k u j
  obtain ⟨_,_,_,a,b⟩ := e.trans j.conv
  exact preRun b (h a)

theorem Essential.renaming (h : Essential i p) (r) : Essential (r i) (ren r p) := by
  intro k q j
  obtain ⟨_,a,rfl⟩ := backRen j
  exact occRen r (h a)

theorem reduceList (n p) :
    ∃ k q, Run k p q ∧ ∀ i, i < n → Occurs i q → Essential i p := by
  induction n with
  | zero => exact ⟨_,_,.nil,by intro; omega⟩
  | succ n ih =>
    obtain ⟨k,q,e,h⟩ := ih
    by_cases b : Essential n p
    · refine ⟨k,q,e,?_⟩
      intro i j g
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j) with rfl|l
      · exact b
      · exact h i l g
    unfold Essential at b
    obtain ⟨_,b⟩ := Classical.not_forall.mp b
    obtain ⟨_,b⟩ := Classical.not_forall.mp b
    obtain ⟨w,d⟩ := Classical.not_forall.mp b
    obtain ⟨_,a,f⟩ := grid e w
    refine ⟨_,_,e.cat a,?_⟩
    intro i j g
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j) with rfl|l
    · exact (d (preRun f g)).elim
    · exact h i l (preRun a g)

theorem minimal (p) : ∃ k q, Run k p q ∧ ∀ i, Occurs i q → Essential i p := by
  obtain ⟨n,c⟩ := Diagram.finiteScope p
  obtain ⟨k,q,e,b⟩ := reduceList n p
  exact ⟨k,q,e,fun i j => b i (occBound c (preRun e j)) j⟩

theorem inFill (h : Fill σ p q) (a : Occurs j p) (b : Essential i (σ j)) : Occurs i q := by
  induction h generalizing i j with
  | slot e =>
    obtain rfl : j = _ := a
    exact b e
  | app _ _ l r => exact Or.imp (fun u => l u b) (fun u => r u b) a
  | abs _ ih => exact ih (i:=i+1) (j:=j+1) a (b.renaming Nat.succ)

theorem pushed (c : Hard σ) (a : Essential j p) (b : Essential i (σ j)) :
    Essential i (sub σ p) := by
  intro k q h
  obtain ⟨_,l,r⟩ := liftRun c h
  exact inFill r (a l) b

theorem restricted {p} (e : ∀ j, Occurs j p → σ j ≈β τ j) : sub σ p ≈β sub τ p := by
  induction p generalizing σ τ with
  | v => exact e _ rfl
  | ap _ _ l r => exact (l (fun _ h => e _ (.inl h))).app (r (fun _ h => e _ (.inr h)))
  | lam _ ih =>
    apply Conv.abs
    apply ih
    intro j h
    cases j with
    | zero => exact .refl _
    | succ j => exact (e j h).map wk fun d => d.rename _

theorem supportIff (c : Hard σ) (i p) :
    Essential i (sub σ p) ↔ ∃ j, Essential j p ∧ Essential i (σ j) := by
  refine ⟨?_,fun ⟨_,a,b⟩ => pushed c a b⟩
  intro h
  obtain ⟨_,q,a,m⟩ := minimal p
  have family (j) : ∃ t, σ j ≈β t ∧ ∀ v, Occurs v t → Essential v (σ j) := by
    obtain ⟨_,t,b,d⟩ := minimal (σ j)
    exact ⟨t,b.conv,d⟩
  let τ := fun i => Classical.choose (family i)
  have info (i) : σ i ≈β τ i ∧ ∀ v, Occurs v (τ i) → Essential v (σ i) :=
    Classical.choose_spec (family i)
  have z : sub σ p ≈β sub τ q :=
    (a.inst _).conv.trans (restricted (fun j _ => (info j).1))
  obtain ⟨j,b,d⟩ := preSub (p:=q) (σ:=τ) ((h.congr z) .nil)
  exact ⟨j,m _ b,(info j).2 _ d⟩

end FrontierResearch.Hierarchy.Seeds
