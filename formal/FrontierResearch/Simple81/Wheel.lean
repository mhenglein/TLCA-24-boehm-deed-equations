import FrontierResearch.Simple81.Machine

/-! Run all six orders from the same history. First group by
rotation, then allow exchange of the two orientations. -/
namespace FrontierResearch.Simple81.Tape
open T Rows Plotkin Orbit
local infixl:72 " ⬝ " => T.ap

def round (x y z h) := three (run x y z h) (run y z x h) (run z x y h)
def wheel (x y z h) := Orbit.two (round x y z h) (round z y x h)

theorem subWheel (σ x y z h) : sub σ (wheel x y z h) =
    wheel (sub σ x) (sub σ y) (sub σ z) (sub σ h) := by
  simp only [wheel,round,subTwo,three,subSeek,subTriple,subRun]
  rfl

variable {x y z h a b c t : T}

theorem triCongr (u : x ≈β a) (v : y ≈β b) (w : z ≈β c) :
    three x y z ≈β three a b c := Orbit.congr (.refl _) (tripleCongr u v w)

theorem roundCongr (u : x ≈β a) (v : y ≈β b) (w : z ≈β c) (l : h ≈β t) :
    round x y z h ≈β round a b c t :=
  triCongr (runCongr u v w l) (runCongr v w u l) (runCongr w u v l)

theorem wheelCongr (u : x ≈β a) (v : y ≈β b) (w : z ≈β c) (l : h ≈β t) :
    wheel x y z h ≈β wheel a b c t :=
  twoCongr (roundCongr u v w l) (roundCongr w v u l)

theorem wheelCycle (x y z h) : wheel x y z h ≈β wheel y z x h :=
  twoCongr (rotate ..) (rotate ..).symm

theorem wheelSwap (x y z h) : wheel x y z h ≈β wheel z y x h := twoSwap ..

theorem roundStep (x y z h) :
    round x y z h ≈β round (x ⬝ edge) (y ⬝ edge) (z ⬝ edge) (pair (bag x y z) h) :=
  triCongr (firstStep ..)
    ((firstStep ..).trans (runCongr (.refl _) (.refl _) (.refl _)
      (pairCongr (cycle ..).symm (.refl _))))
    ((firstStep ..).trans (runCongr (.refl _) (.refl _) (.refl _)
      (pairCongr (cycle ..) (.refl _))))

theorem wheelStep (x y z h) :
    wheel x y z h ≈β wheel (x ⬝ edge) (y ⬝ edge) (z ⬝ edge) (pair (bag x y z) h) :=
  twoCongr (roundStep ..) ((roundStep ..).trans (roundCongr (.refl _) (.refl _) (.refl _)
    (pairCongr (Orbit.reverse ..) (.refl _))))

theorem histCycle (x y z h n) : history x y z h n ≈β history y z x h n := by
  induction n with
  | zero => exact .refl _
  | succ _ ih => exact pairCongr (cycle ..) ih

theorem histSwap (x y z h n) : history x y z h n ≈β history z y x h n := by
  induction n with
  | zero => exact .refl _
  | succ _ ih => exact pairCongr (Orbit.reverse ..) ih

theorem roundMatch (e : round x y z h ≈β round a b c t) :
    ∃ m n, history x y z h (m+1) ≈β history a b c t (n+1) := by
  rcases threeCases e with ⟨u,_⟩|⟨_,_,u⟩|⟨_,u,_⟩
  · exact histories u
  · obtain ⟨m,n,l⟩ := histories u
    exact ⟨m,n,l.trans (histCycle ..)⟩
  · obtain ⟨m,n,l⟩ := histories u
    exact ⟨m,n,l.trans (histCycle ..).symm⟩

theorem wheelMatch (e : wheel x y z h ≈β wheel a b c t) :
    ∃ m n, history x y z h (m+1) ≈β history a b c t (n+1) := by
  rcases twoCases e with ⟨u,_⟩|⟨_,u⟩
  · exact roundMatch u
  · obtain ⟨m,n,l⟩ := roundMatch u
    exact ⟨m,n,l.trans (histSwap ..)⟩

end FrontierResearch.Simple81.Tape
