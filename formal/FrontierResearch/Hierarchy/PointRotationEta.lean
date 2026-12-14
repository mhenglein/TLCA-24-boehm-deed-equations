import FrontierResearch.Hierarchy.PointSleeve

/-! Orbit agreement and recognition of a periodic expansion. -/
namespace FrontierResearch.Hierarchy.Windowed
open T Rows Plotkin Budget
open Rotation (iter shifted)
local infixl:72 " ⬝ " => T.ap

def layers (t : T) : Nat → T
  | 0 => t
  | i+1 => layer (layers t i)

theorem deep {t} (r : Rigid t) (i) : Rigid (layers t i) := by
  cases i with
  | zero => exact r
  | succ => exact layerHard _

theorem layersIff {t u} (r : Rigid t) (s : Rigid u) (i) :
    layers t i ≈β layers u i ↔ t ≈β u := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    exact ⟨fun h => ih.mp (reflectLayer (deep r _) (deep s _) h),
      fun h => layerCongr (ih.mpr h)⟩

theorem layersEta (x k) : layers (eta x) (k+1) ≈β layers x (k+1) := by
  induction k with
  | zero => exact stable _
  | succ i ih => exact layerCongr ih

theorem unroll (f x i) : roll f x ≈β layers (roll f (iter f x i)) i := by
  induction i generalizing x with
  | zero => exact .refl _
  | succ i ih =>
    rw [← shifted,layers]
    exact (expand ..).trans (layerCongr (ih _))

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
    rw [changeSides (unroll f x i) (unroll g y i),layersIff (rigid _ _) (rigid _ _)]
    exact change h e

theorem period (f x k) :
    roll f x ≈β layers (roll f x) k ↔
    ∃ i, iter f (iter f x k) i ≈β iter f x i := by
  rw [changeSides (unroll f x k) (Conv.refl _),layersIff (rigid _ _) (rigid _ _),exactOrbit]
  exact ⟨And.right,fun h => ⟨.refl _,h⟩⟩

theorem marked {d} (h : Rigid d) (k) :
    eta d ≈β eta (layers (eta d) (k+1)) ↔ d ≈β layers d (k+1) := by
  rw [changeSides (Conv.refl _) (etaCongr (layersEta ..))]
  exact ⟨strip h (deep h _),etaCongr⟩

theorem periodEta (f x k) :
    eta (roll f x) ≈β eta (layers (eta (roll f x)) (k+1)) ↔
    ∃ i, iter f (iter f x (k+1)) i ≈β iter f x i := by
  rw [marked (rigid _ _),period]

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

end FrontierResearch.Hierarchy.Windowed
