import FrontierResearch.Simple81.Machine

/-! Run all six orders from the same history. First group by
rotation, then allow exchange of the two orientations. -/
namespace FrontierResearch.Simple81.Tape
open T Rows Plotkin Orbit
local infixl:72 " ⬝ " => T.ap

variable (L : Recorder)

def round (x y z h) := three (run L x y z h) (run L y z x h) (run L z x y h)
def wheel (x y z h) := Orbit.two (round L x y z h) (round L z y x h)

theorem subWheel (σ x y z h) : sub σ (wheel L x y z h) =
    wheel L (sub σ x) (sub σ y) (sub σ z) (sub σ h) := by
  simp only [wheel,round,subTwo,three,subSeek,subTriple,subRun]
  rfl

variable {x y z h a b c t : T}

theorem triCongr (u : x ≈β a) (v : y ≈β b) (w : z ≈β c) :
    three x y z ≈β three a b c := Orbit.congr (.refl _) (tripleCongr u v w)

theorem roundCongr (u : x ≈β a) (v : y ≈β b) (w : z ≈β c) (l : h ≈β t) :
    round L x y z h ≈β round L a b c t :=
  triCongr (runCongr L u v w l) (runCongr L v w u l) (runCongr L w u v l)

theorem wheelCongr (u : x ≈β a) (v : y ≈β b) (w : z ≈β c) (l : h ≈β t) :
    wheel L x y z h ≈β wheel L a b c t :=
  twoCongr (roundCongr L u v w l) (roundCongr L w v u l)

theorem wheelCycle (x y z h) : wheel L x y z h ≈β wheel L y z x h :=
  twoCongr (rotate ..) (rotate ..).symm

theorem wheelSwap (x y z h) : wheel L x y z h ≈β wheel L z y x h := twoSwap ..

theorem roundStep (x y z h) :
    round L x y z h ≈β round L (x ⬝ edge) (y ⬝ edge) (z ⬝ edge) (pair (L.write x y z) h) :=
  triCongr (firstStep ..)
    ((firstStep ..).trans (runCongr L (.refl _) (.refl _) (.refl _)
      (pairCongr (L.cycle ..).symm (.refl _))))
    ((firstStep ..).trans (runCongr L (.refl _) (.refl _) (.refl _)
      (pairCongr (L.cycle ..) (.refl _))))

theorem wheelStep (x y z h) :
    wheel L x y z h ≈β wheel L (x ⬝ edge) (y ⬝ edge) (z ⬝ edge) (pair (L.write x y z) h) :=
  twoCongr (roundStep ..) ((roundStep ..).trans (roundCongr L (.refl _) (.refl _) (.refl _)
    (pairCongr (L.flip ..) (.refl _))))

theorem histCycle (x y z h n) : history L x y z h n ≈β history L y z x h n := by
  induction n with
  | zero => exact .refl _
  | succ _ ih => exact pairCongr (L.cycle ..) ih

theorem histSwap (x y z h n) : history L x y z h n ≈β history L z y x h n := by
  induction n with
  | zero => exact .refl _
  | succ _ ih => exact pairCongr (L.flip ..) ih

theorem roundMatch {L : Recorder} (e : round L x y z h ≈β round L a b c t) :
    ∃ m n, history L x y z h (m+1) ≈β history L a b c t (n+1) := by
  rcases threeCases e with ⟨u,_⟩|⟨_,_,u⟩|⟨_,u,_⟩
  · exact histories u
  · obtain ⟨m,n,l⟩ := histories u
    exact ⟨m,n,l.trans (histCycle ..)⟩
  · obtain ⟨m,n,l⟩ := histories u
    exact ⟨m,n,l.trans (histCycle ..).symm⟩

theorem wheelMatch {L : Recorder} (e : wheel L x y z h ≈β wheel L a b c t) :
    ∃ m n, history L x y z h (m+1) ≈β history L a b c t (n+1) := by
  rcases twoCases e with ⟨u,_⟩|⟨_,u⟩
  · exact roundMatch u
  · obtain ⟨m,n,l⟩ := roundMatch u
    exact ⟨m,n,l.trans (histSwap ..)⟩

end FrontierResearch.Simple81.Tape
