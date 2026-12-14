import FrontierResearch.Hierarchy.PointRotor

/-! Exact equality of two protected orbits. Arbitrary time alignment is
not allowed. The iterates must agree after the same number of steps. -/
namespace FrontierResearch.Hierarchy.Rotation
open T Budget Rows
local infixl:72 " ⬝ " => T.ap

theorem complete (f x) : Completes (Track f x 0) := by
  intro t v h k
  obtain ⟨w,g,_,j⟩ := h.finish (Budget.unrestricted k)
  exact ⟨w,g,j⟩

theorem kept (f x) : Kept (Track f x 0) := by
  intro t v h k
  obtain ⟨w,_,g,j⟩ := h.finish k
  exact (g rfl).symm ▸ j

theorem initial (f x) : Track f x 0 (roll f x) := .call (.refl _) (.refl _)

theorem exactOrbit (f g x y) :
    roll f x ≈β roll g y ↔ f ≈β g ∧ ∃ i, iter f x i ≈β iter g y i := by
  constructor
  · intro e
    obtain ⟨_,p,q⟩ := projectEqual (complete f x) (complete g y) (kept f x) (kept g y)
      (initial ..) (initial ..) e
    exact p.matching q
  · rintro ⟨h,i,e⟩
    rw [changeSides (unroll f x i) (unroll g y i),layersIff]
    exact change h e

theorem period (f x k) :
    roll f x ≈β layers (roll f x) k ↔
    ∃ i, iter f (iter f x k) i ≈β iter f x i := by
  rw [changeSides (unroll f x k) (Conv.refl _),layersIff,exactOrbit]
  exact ⟨And.right,fun h => ⟨.refl _,h⟩⟩

def machine := wrap 2 (roll (v 1) (v 0))

theorem machineClosed : Closed machine :=
  have a := Plotkin.bigger (gateData source).1 2
  ⟨⟨⟨⟨a,a⟩,Nat.lt_succ_self 1⟩,by change 0 < 2; decide⟩,Nat.zero_lt_succ _⟩

theorem run (f x) : machine ⬝ f ⬝ x ≈β roll f x := by
  have e := full 2 (roll (v 1) (v 0)) (push x (one f))
  rw [subRoll] at e
  exact e

theorem kernel (f g x y) :
    machine ⬝ f ⬝ x ≈β machine ⬝ g ⬝ y ↔
      f ≈β g ∧ ∃ i, iter f x i ≈β iter g y i := by
  rw [changeSides (run ..) (run ..),exactOrbit]

end FrontierResearch.Hierarchy.Rotation
