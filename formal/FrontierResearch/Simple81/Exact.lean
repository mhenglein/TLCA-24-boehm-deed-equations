import FrontierResearch.Simple81.Reverse

/-! Final lower-order comparison at any common arity at least two.
No bound on the depth of the competing vector is required. -/
namespace FrontierResearch.Simple81.Vector
open T Information

/-- Among the four vectors with the two reference features, each
can be selected by a single η-free deed. -/
theorem selectDirect {n c} (hc : Markers (n+2) c) {v : Vector} (hv : v.survives) :
    ∃ s, CleanDeed s ∧ ∀ w : Vector, w.survives → (w.accepts n c s ↔ w = v) := by
  obtain ⟨a,b,i,k⟩ := (survivor v).mp hv
  have choose : ∃ s, CleanDeed s ∧ ∀ w : Vector, w.survives →
      (w.accepts n c s ↔ w.i = v.i ∧ w.k = v.k) := by
    rcases (show v.k = 0 ∨ v.k = 1 by omega) with h|h
    · rw [h]; exact Tape.deed hc i
    · rw [h]; exact Tape.Replace.deed hc i
  obtain ⟨s,cs,g⟩ := choose
  refine ⟨s,cs,fun w hw => ?_⟩
  rw [g _ hw]
  constructor
  · rintro ⟨r,t⟩
    obtain ⟨x,y,_⟩ := (survivor _).mp hw
    cases v; cases w
    simp only at a b r t x y
    simp only [r,t,a,b,x,y]
  · rintro rfl; exact ⟨rfl,rfl⟩

/-- For any two distinct vectors with at least one survivor, both
inclusions fail on actual η-free deeds. -/
theorem both {n c} (hc : Markers (n+2) c) {v w : Vector}
    (hv : v.survives) (ne : v ≠ w) : separates n c v w ∧ separates n c w v := by
  by_cases hw : w.survives
  · obtain ⟨s,cs,f⟩ := selectDirect hc hv
    obtain ⟨t,ct,g⟩ := selectDirect hc hw
    exact ⟨⟨s,cs,(f v hv).mpr rfl,fun h => ne ((f w hw).mp h).symm⟩,
      ⟨t,ct,(g w hw).mpr rfl,fun h => ne ((g v hv).mp h)⟩⟩
  · exact ⟨distinguish hc (fun h => hw ⟨h.1.symm.trans hv.1,h.2.symm.trans hv.2⟩),
      distinguish hc (fun h => hw ⟨h.1.trans hv.1,h.2.trans hv.2⟩)⟩

theorem competitors {n c} (hc : Markers (n+2) c) {v : Vector} (h : v ≠ reference) :
    separates n c reference v ∧ separates n c v reference :=
  both hc ⟨rfl,rfl⟩ (Ne.symm h)

def subset (n : Nat) (c : Env) (v w : Vector) :=
  EncodedInclusion c (side n false v.i v.j) (side n true v.k v.l)
    (side n false w.i w.j) (side n true w.k w.l)

theorem notSubset {n c} (hc : Markers (n+2) c) {v w : Vector}
    (e : separates n c v w) : ¬subset n c v w := by
  rintro inc
  obtain ⟨s,cs,yes,no⟩ := e
  exact no ((w.normalizedIff hc s).mpr (inc s cs.1.1 ((v.normalizedIff hc s).mp yes)))

/-- The two inclusions of normalized solution sets each characterize
the reference independently. Quantify over all closed probes. -/
theorem comparison {n c} (hc : Markers (n+2) c) (v : Vector) :
    (subset n c reference v ↔ v = reference) ∧
    (subset n c v reference ↔ v = reference) := by
  by_cases h : v = reference
  · subst v
    have s : subset n c reference reference := fun _ _ e => e
    exact ⟨iff_of_true s rfl,iff_of_true s rfl⟩
  · obtain ⟨a,b⟩ := competitors hc h
    exact ⟨iff_of_false (notSubset hc a) h,iff_of_false (notSubset hc b) h⟩

end FrontierResearch.Simple81.Vector
