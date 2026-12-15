import FrontierResearch.Simple81.Direct

/-! Identify three chosen classes, without making the order of
the three parameters observable. No freshness assumptions. -/
namespace FrontierResearch.Simple81.Pool
open T Plotkin Orbit Hierarchy.Merge
local infixl:72 " ⬝ " => T.ap

def Hit (a b c t : T) := t ≈β a ∨ t ≈β b ∨ t ≈β c
def fuse (a b c t) := merge (merge a b a) (merge a b c) (merge a b t)
def entry (a b c t) := pair (triple a b c) (fuse a b c t)
def arm (a b c t) := Orbit.two (entry a b c t) (entry a c b t)
def pool (a b c t) := bag (arm a b c t) (arm b c a t) (arm c a b t)

variable {a b c x y z t u : T}

theorem subPool (σ a b c t) :
    sub σ (pool a b c t) = pool (sub σ a) (sub σ b) (sub σ c) (sub σ t) := by
  simp only [pool,arm,entry,fuse,subBag,subTwo,subPair,subTriple,subMerge]

theorem mergeCongr (e : a ≈β x) (f : b ≈β y) (j : t ≈β u) :
    merge a b t ≈β merge x y u :=
  ((((Conv.refl _).app e).app j).app
    (((Conv.refl _).app f).app (.refl _))).app (.refl _)

theorem entryCongr (e : a ≈β x) (f : b ≈β y) (g : c ≈β z) (j : t ≈β u) :
    entry a b c t ≈β entry x y z u :=
  pairCongr (tripleCongr e f g) (mergeCongr (mergeCongr e f e) (mergeCongr e f g)
    (mergeCongr e f j))

theorem armCongr (e : a ≈β x) (f : b ≈β y) (g : c ≈β z) (j : t ≈β u) :
    arm a b c t ≈β arm x y z u :=
  twoCongr (entryCongr e f g j) (entryCongr e g f j)

theorem poolCongr (e : a ≈β x) (f : b ≈β y) (g : c ≈β z) (j : t ≈β u) :
    pool a b c t ≈β pool x y z u :=
  bagCongr (armCongr e f g j) (armCongr f g e j) (armCongr g e f j)

theorem rotate (a b c t) : pool a b c t ≈β pool b c a t := cycle ..

theorem reverse (a b c t) : pool a b c t ≈β pool c b a t :=
  (Orbit.reverse ..).trans (bagCongr (twoSwap ..) (twoSwap ..) (twoSwap ..))

theorem Hit.rot (h : Hit a b c t) : Hit b c a t := by
  rcases h with e|e|e
  · exact .inr (.inr e)
  · exact .inl e
  · exact .inr (.inl e)

theorem Hit.flip (h : Hit a b c t) : Hit a c b t :=
  h.imp id Or.symm

theorem fused (h : Hit a b c t) : fuse a b c t ≈β fuse a b c a := by
  rcases h with e|e|e
  · exact congrData _ _ (congrData _ _ e)
  · exact congrData _ _ ((congrData _ _ e).trans (identify a b).symm)
  · exact (congrData _ _ (congrData _ _ e)).trans (identify _ _).symm

theorem armHit (h : Hit a b c t) (k : Hit a b c u) :
    arm a b c t ≈β arm a b c u :=
  twoCongr (pairCongr (.refl _) ((fused h).trans (fused k).symm))
    (pairCongr (.refl _) ((fused h.flip).trans (fused k.flip).symm))

theorem pooled (h : Hit a b c t) (k : Hit a b c u) :
    pool a b c t ≈β pool a b c u :=
  bagCongr (armHit h k) (armHit h.rot k.rot) (armHit h.rot.rot k.rot.rot)

theorem recoverFuse (h : ¬Hit a b c t) (e : fuse a b c t ≈β fuse a b c u) : t ≈β u := by
  have clean {v} (j : merge a b t ≈β merge a b v) : t ≈β v := by
    rcases (mergeIff ..).mp j with f|⟨f,_⟩|⟨f,_⟩
    · exact f
    · exact (h (.inl f)).elim
    · exact (h (.inr (.inl f))).elim
  rcases (mergeIff ..).mp e with f|⟨f,_⟩|⟨f,_⟩
  · exact clean f
  · exact (h (.inl (clean f))).elim
  · exact (h (.inr (.inr (clean f)))).elim

theorem recoverEntry (h : ¬Hit a b c t) (e : entry a b c t ≈β entry x y z u) : t ≈β u := by
  obtain ⟨p,q,r⟩ := tripleInj (pairInj e).1
  have j := e.trans (entryCongr p q r (.refl _)).symm
  exact recoverFuse h (pairInj j).2

theorem recoverArm (h : ¬Hit a b c t) (e : arm a b c t ≈β arm x y z u) : t ≈β u := by
  rcases twoCases e with ⟨j,_⟩|⟨_,j⟩ <;> exact recoverEntry h j

theorem recover (h : ¬Hit a b c t) (e : pool a b c t ≈β pool x y z u) : t ≈β u := by
  rcases Tape.member e with j|j|j <;> exact recoverArm h j

end FrontierResearch.Simple81.Pool
