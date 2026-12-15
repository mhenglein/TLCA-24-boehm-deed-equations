import FrontierResearch.Simple81.Offset

/-! A test for i0k1 with k=1. The two live triples are compared
after one update. The history carries the separately labelled start. -/
namespace FrontierResearch.Simple81.Tape.Replace
open T Rows Plotkin Orbit Information
local infixl:72 " ⬝ " => T.ap

def probe (j x y z) :=
  wheel logbook (x ⬝ edge) (y ⬝ root ⬝ edge ⬝ edge) (z ⬝ edge)
    (pair (shown y (bag x (y ⬝ root ⬝ edge) z)) (initial j y))

theorem subProbe (j σ x y z) :
    sub σ (probe j x y z) = probe j (sub σ x) (sub σ y) (sub σ z) := by
  simp only [probe,subWheel,subShown,subBag,subInitial,subPair,sub,fixed shut,fixed closedEdge]

theorem symmetric (j x y z) : probe j x y z ≈β probe j z y x :=
  (wheelSwap ..).trans (wheelCongr logbook (.refl _) (.refl _) (.refl _)
    (pairCongr (labelCongr (.refl _) (.refl _) (.refl _) (Orbit.reverse ..)) (.refl _)))

def onLeft (j i) :=
  wheel logbook (v 0 ⬝ edge) root (v 0 ⬝ root ⬝ edge) (lhs j i)
def onRight (j k) :=
  wheel logbook (root ⬝ edge) (v 0 ⬝ root ⬝ edge ⬝ edge)
    (v 0 ⬝ edge ⬝ edge) (rhs j k)

theorem startLeft {i} (j) (hi : i ≤ 1) :
    probe j (v 0) (direct i) (v 0 ⬝ root) ≈β onLeft j i := by
  have g := (applied hi root).app (Conv.refl edge)
  have r := (g.app (Conv.refl edge)).trans unfoldRoot.symm
  exact wheelCongr logbook (.refl _) r (.refl _)
    (pairCongr (labelCongr (.refl _) g (applied hi edge)
      (bagCongr (.refl _) g (.refl _))) (.refl _))

theorem startRight {k} (j) (hk : k ≤ 1) :
    probe j (direct k) (v 0) (v 0 ⬝ edge) ≈β onRight j k :=
  wheelCongr logbook (applied hk edge) (.refl _) (.refl _) (.refl _)

theorem firstLaw {i j k} (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1) :
    probe j (v 0) (direct i) (v 0 ⬝ root) ≈β probe j (direct k) (v 0) (v 0 ⬝ edge) ↔
      i = j ∧ k = 1 := by
  rw [changeSides (startLeft j hi) (startRight j hk)]
  constructor
  · intro h
    obtain ⟨m,n,e⟩ := wheelMatch h
    exact aligned hi hj hk (m:=m+1) (n:=n+1) e
  · rintro ⟨rfl,rfl⟩
    apply Conv.trans (wheelStep ..)
    apply Conv.trans (wheelCycle ..)
    exact wheelCongr logbook (.refl _) (.refl _) (.refl _)
      (pairCongr ((firstIff hk).mpr rfl)
        (pairCongr (.refl _) ((initialIff hi hi).mpr rfl)))

theorem target (n) {j} (hj : j ≤ 1) : ∃ a, Closed a ∧ ∀ i k, i ≤ 1 → k ≤ 1 →
    (atRow (install n a root) n i 0 k 1 ↔ i = j ∧ k = 1) := by
  obtain ⟨a,ca,g⟩ := realizeThree _ (subProbe j)
  have sw := g.swap (symmetric j)
  refine ⟨a,ca,fun i k hi hk => ?_⟩
  rw [atRow,installSide ca shut,installSide ca shut,cancelTwo rigid,and_iff_left sw]
  exact (changeSides (g ..) (g ..)).trans (firstLaw hi hj hk)

theorem deed {n c} (hc : Markers (n+2) c) {j} (hj : j ≤ 1) :
    ∃ s, CleanDeed s ∧ ∀ v : Vector, v.survives →
      (v.accepts n c s ↔ v.i = j ∧ v.k = 1) := by
  obtain ⟨a,ca,k⟩ := target n hj
  obtain ⟨s,cs,f⟩ := Reading.realize hc
    ⟨install n a root,fun i _ => installClosed ca shut n i⟩
  refine ⟨s,cs,fun v hv => ?_⟩
  obtain ⟨u,w,hi,hk⟩ := (Vector.survivor _).mp hv
  change encodedBit _ _ _ v.j _ v.l _ ↔ _
  rw [u,w]
  exact (f _ _ (input ..) (input ..)).trans (k _ _ hi hk)

end FrontierResearch.Simple81.Tape.Replace
