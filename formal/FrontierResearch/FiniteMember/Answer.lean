import FrontierResearch.FiniteMember.Realization

/-! Q005. A two-element counterexample in each common arity above one.
The same probes work for both conventions on η. -/
namespace FrontierResearch.FiniteMember
open T Diagram Probe

/-- The two probes are distinct even modulo unrestricted β conversion. -/
theorem distinct {n c s t} (a : Refines n c (n+1) s) (b : Refines n c 0 t) :
    ¬ s ≈β t := by
  intro e
  apply alone (.inl rfl) a
  apply restrict
  intro p q u w hp hq hu hw bits
  apply joint a b _ _ _ _ hp hq hu hw
  have z := bits s (by simp)
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hs|ht
  · rwa [hs]
  · rw [ht]
    have transfer (f g : T) : Solves f g s ↔ Solves f g t :=
      changeSides ((Conv.refl _).app e) ((Conv.refl _).app e)
    exact (transfer _ _).symm.trans (z.trans (transfer _ _))

/-- Joint sufficiency and failure of both singleton lists, allowing
any readout. -/
def PairOnly (good : T → Prop) (m : Nat) (c : Env) (s t : T) :=
  Sufficient good m c ident [s,t] ∧
    ¬ Sufficient good m c ident [s] ∧ ¬ Sufficient good m c ident [t]

theorem twoProbes {n c} (hc : Markers (n+2) c) :
    ∃ s t, Closed s ∧ Closed t ∧ ¬ s ≈β t ∧
      PairOnly (CleanBody (n+2)) (n+2) c s t ∧
      PairOnly (CleanInput (n+2)) (n+2) c s t := by
  obtain ⟨s,cs,a⟩ := markedProbe hc (n+1)
  obtain ⟨t,ct,b⟩ := markedProbe hc 0
  have left := alone (.inl rfl) a
  have right := alone (.inr rfl) b
  have suff := joint a b
  exact ⟨s,t,cs,ct,distinct a b,⟨suff,fun g => left (restrict g),fun g => right (restrict g)⟩,
    restrict suff,left,right⟩

/-- An inhabited binary instance with the two projection markers. -/
theorem binary :
    ∃ s t, Closed s ∧ Closed t ∧ ¬ s ≈β t ∧
      PairOnly (CleanBody 2) 2 (markers 2) s t ∧
      PairOnly (CleanInput 2) 2 (markers 2) s t :=
  twoProbes (n:=0) (selectors 2)

/-- The precise universal assertion of issue 60 at a fixed arity. -/
def HasMember (good : T → Prop) (m : Nat) (c : Env) :=
  ∀ ss : List T, (∀ s ∈ ss, Closed s) → Sufficient good m c ident ss →
    ∃ s ∈ ss, Sufficient good m c ident [s]

theorem PairOnly.refutes {s t m c good} (h : PairOnly good m c s t)
    (cs : Closed s) (ct : Closed t) : ¬ HasMember good m c := by
  intro claim
  obtain ⟨u,hu,g⟩ := claim [s,t] (by simp [cs,ct]) h.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact h.2.1 g
  · exact h.2.2 g

theorem answer {n c} (hc : Markers (n+2) c) :
    ¬ HasMember (CleanBody (n+2)) (n+2) c ∧
    ¬ HasMember (CleanInput (n+2)) (n+2) c := by
  obtain ⟨_,_,cs,ct,_,a,b⟩ := twoProbes hc
  exact ⟨a.refutes cs ct,b.refutes cs ct⟩

end FrontierResearch.FiniteMember
