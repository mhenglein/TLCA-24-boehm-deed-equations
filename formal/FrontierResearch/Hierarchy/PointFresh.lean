import FrontierResearch.Hierarchy.PointShelter

/-! One excluded index per fixed value is enough. The finite case
uses an arbitrary index type Fin k, including k = 0. -/
namespace FrontierResearch.Hierarchy.Stock
open T Rows

def pool {ι : Type} (s : ι → T) (p : T) := ∃ i, s i = p

theorem exceptions {ι : Type} (s : ι → T) :
    ∃ bad : ι → Nat, ∀ i, (∀ j, bad j ≠ i) → Safe (pool s) (stone i) := by
  classical
  let P (j : ι) (i : Nat) := Occurrence (pool s) (stone i) (s j)
  have ex (j) : ∃ i, (∃ k, P j k) → P j i := by
    by_cases h : ∃ k, P j k
    · obtain ⟨i,u⟩ := h
      exact ⟨i,fun _ => u⟩
    · exact ⟨0,fun e => (h e).elim⟩
  refine ⟨fun j => Classical.choose (ex j),fun i h => ?_⟩
  apply Alternative.safe (stoneAtom i)
  rintro _ ⟨j,rfl⟩ u
  exact ⟨_,stoneAtom _,fun e => h j (stoneInj e.symm),
    Classical.choose_spec (ex j) ⟨i,u⟩⟩

theorem either (x) {a b : T} (ta : Atom a) (tb : Atom b) (ne : ¬ a ≈β b) :
    Safe (Eq x) a ∨ Safe (Eq x) b := by
  by_cases p : Occurrence (Eq x) a x
  · apply Or.inr
    apply Alternative.safe tb
    rintro _ rfl _
    exact ⟨a,ta,fun e => ne e.symm,p⟩
  · exact Or.inl (by rintro _ rfl; exact p)

theorem atMostOne (x) : ∃ j, ∀ i, j ≠ i → Safe (Eq x) (stone i) := by
  by_cases p : ∃ j, ¬ Safe (Eq x) (stone j)
  · obtain ⟨j,h⟩ := p
    refine ⟨j,fun i ne => ?_⟩
    exact (either x (stoneAtom j) (stoneAtom i) (fun e => ne (stoneInj e))).resolve_left h
  · exact ⟨0,fun i _ => Classical.byContradiction fun h => p ⟨i,h⟩⟩

end FrontierResearch.Hierarchy.Stock
