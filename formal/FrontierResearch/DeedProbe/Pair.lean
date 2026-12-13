import FrontierResearch.DeedProbe.Wrap
import FrontierResearch.FiniteMember.Answer

/-! The two binary projections erase to I on the list [I,I].
Transfer the two refinements from issue 60 to actual η-free deeds. -/
namespace FrontierResearch.DeedProbe
open T Diagram Probe FiniteMember

theorem projections : Resets 2 (markers 2) [ident,ident] := by
  constructor
  · intro x hx
    have e : x = ident := by simpa using hx
    exact e.symm ▸ safeI
  · intro i hi
    let a : Env := fun _ => ident
    change feed 2 (wrap 2 (v i)) a ≈β ident
    exact (full ..).trans (by rw [sub,slot hi]; exact .refl _)

/-- The two probes are fixed before the bodies are chosen. The
refinements imply the OR rule by FiniteMember.either. -/
def Witnesses (n : Nat) (c : Env) :=
  ∃ s t, Deed s ∧ EtaFree s ∧ Deed t ∧ EtaFree t ∧ ¬ s ≈β t ∧
    Refines n c (n+1) s ∧ Refines n c 0 t ∧
    PairOnly (CleanBody (n+2)) (n+2) c s t ∧
    PairOnly (CleanInput (n+2)) (n+2) c s t

theorem pairFrom {n c xs} (hc : Markers (n+2) c) (g : Resets (n+2) c xs) :
    Witnesses n c := by
  have oneSlot (j) : ∃ s, Deed s ∧ EtaFree s ∧ Refines n c j s := by
    obtain ⟨s,cl,r⟩ := markedProbe hc j
    obtain ⟨d,e⟩ := isDeed cl g.1
    exact ⟨_,d,e,fun p q hp hq => (sameBit hc g cl hp.1 hq.1).trans (r p q hp hq)⟩
  obtain ⟨s,ds,es,a⟩ := oneSlot (n+1)
  obtain ⟨t,dt,et,b⟩ := oneSlot 0
  have left := alone (.inl rfl) a
  have right := alone (.inr rfl) b
  have both := joint a b
  exact ⟨s,t,ds,es,dt,et,distinct a b,a,b,
    ⟨both,fun u => left (restrict u),fun u => right (restrict u)⟩,
    restrict both,left,right⟩

/-- Two probes at arity two, with the usual projections as markers. -/
theorem binary : Witnesses 0 (markers 2) := pairFrom (selectors 2) projections

end FrontierResearch.DeedProbe
