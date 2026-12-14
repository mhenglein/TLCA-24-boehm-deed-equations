import FrontierResearch.Hierarchy.Reduction

/-! Explicit last quantifier block for point recovery. Input guards
check scope, neutrality and normality, and Closed checks scope alone. -/
namespace FrontierResearch.Hierarchy
open T Probe Candidate Semi Diagonal
local infixl:72 " ⬝ " => T.ap

theorem unrestricted {n c x s} (h : Markers (n+2) c) :
    Enough (Input (n+2)) (n+2) c x s ↔
      ∀ p q, Input (n+2) p → Input (n+2) q →
        equivalent (sub (readings s c) p) (sub (readings s c) q)
          (sub (row (n+1) x) p) (sub (row (n+1) x) q) := by
  simp only [sameIff]
  apply singletonIff h (fun _ t => t)
  obtain ⟨a,b,_,g⟩ := Probe.controls n x
  exact ⟨_,_,a.1,b.1,g⟩

abbrev Replies := Script × Script
def valid (p q u w : T) (j : Script) (k : Replies) : Prop :=
  (joinTest p q j = true → joinTest u w k.1 = true) ∧
  (joinTest u w j = true → joinTest p q k.2 = true)

theorem validIff (p q u w) : equivalent p q u w ↔ ∀ j, ∃ k, valid p q u w j k := by
  constructor
  · intro h j
    obtain ⟨a,b,g⟩ := h j
    exact ⟨(a,b),g⟩
  · intro h j
    obtain ⟨k,g⟩ := h j
    exact ⟨k.1,k.2,g⟩

theorem move {F : T → Script → Replies → Prop} {G : Script → Replies → Prop} :
    ((∀ s, Closed s → ∀ i, ∃ r, F s i r) → ∀ j, ∃ t, G j t) ↔
      ∀ j, ∃ s i t, ∀ r, (Closed s → F s i r) → G j t := by
  constructor
  · intro h j
    by_cases a : ∀ s, Closed s → ∀ i, ∃ r, F s i r
    · obtain ⟨t,e⟩ := h a j
      exact ⟨ident,j,t,fun _ _ => e⟩
    · obtain ⟨s,b⟩ := Classical.not_forall.mp a
      obtain ⟨c,d⟩ := Classical.not_imp.mp b
      obtain ⟨i,g⟩ := Classical.not_forall.mp d
      exact ⟨s,i,(j,j),fun r f => (g ⟨r,f c⟩).elim⟩
  · intro h a j
    obtain ⟨s,i,t,d⟩ := h j
    refine ⟨t,?_⟩
    by_cases c : Closed s
    · obtain ⟨r,e⟩ := a s c i
      exact d r (fun _ => e)
    · exact d (j,j) (fun e => (c e).elim)

theorem pointBound (m c x) :
    Point Closed m c x ↔ ∀ p q u w,
      Input m p → Input m q → Input m u → Input m w →
      ∀ j, ∃ s i t, ∀ r,
        (Closed s → valid (normalized c p ⬝ s) (normalized c q ⬝ s)
          (normalized c u ⬝ s) (normalized c w ⬝ s) i r) →
        valid (wrap m p ⬝ x) (wrap m q ⬝ x) (wrap m u ⬝ x) (wrap m w ⬝ x) j t := by
  rw [pointForm]
  simp only [validIff]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => move

end FrontierResearch.Hierarchy
