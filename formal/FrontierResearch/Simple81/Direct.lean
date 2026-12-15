import FrontierResearch.Simple81.Align

/-! One rigid row accepts exactly the chosen member with right
direct site 0 among the four survivors. In particular the reference
has a separator against every distinct vector. -/
namespace FrontierResearch.Simple81.Tape
open T Rows Plotkin Orbit Information
local infixl:72 " ⬝ " => T.ap

def probe (j x y z) := wheel plain x (y ⬝ root ⬝ edge) z (start j y)

theorem subProbe (j σ x y z) :
    sub σ (probe j x y z) = probe j (sub σ x) (sub σ y) (sub σ z) := by
  simp only [probe,subWheel,subStart,sub,fixed shut,fixed closedEdge]

theorem firstLaw {i j k} (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1) :
    probe j (v 0) (direct i) (v 0 ⬝ root) ≈β probe j (direct k) (v 0) (v 0 ⬝ edge) ↔
      i = j ∧ k = 0 := by
  have p : probe j (v 0) (direct i) (v 0 ⬝ root) ≈β
      wheel plain (v 0) middle (v 0 ⬝ root) (start j (direct i)) :=
    wheelCongr plain (.refl _) ((applied hi root).app (.refl _)) (.refl _) (.refl _)
  constructor
  · intro h
    obtain ⟨m,n,e⟩ := wheelMatch (p.symm.trans h)
    have g := aligned hi hj hk (m:=m+1) (n:=n+1) e
    exact ⟨g.2.1,g.2.2 (Nat.succ_ne_zero _)⟩
  · rintro ⟨rfl,rfl⟩
    apply Conv.trans p
    apply Conv.trans (wheelStep ..)
    apply Conv.trans (wheelCycle ..)
    exact wheelCongr plain unfoldRoot.symm (.refl _) (.refl _)
      (pairCongr (.refl _) ((startIff hi hi).mpr rfl))

theorem target (n) {j} (hj : j ≤ 1) : ∃ a, Closed a ∧ ∀ i k, i ≤ 1 → k ≤ 1 →
    (atRow (install n a root) n i 0 k 1 ↔ i = j ∧ k = 0) := by
  obtain ⟨a,ca,g⟩ := realizeThree _ (subProbe j)
  have sw := g.swap (fun _ _ _ => wheelSwap ..)
  refine ⟨a,ca,fun i k hi hk => ?_⟩
  rw [atRow,installSide ca shut,installSide ca shut,cancelTwo rigid,and_iff_left sw]
  exact (changeSides (g ..) (g ..)).trans (firstLaw hi hj hk)

theorem deed {n c} (hc : Markers (n+2) c) {j} (hj : j ≤ 1) :
    ∃ s, CleanDeed s ∧ ∀ v : Vector, v.survives →
      (v.accepts n c s ↔ v.i = j ∧ v.k = 0) := by
  obtain ⟨a,ca,k⟩ := target n hj
  obtain ⟨s,cs,f⟩ := Reading.realize hc
    ⟨install n a root,fun i _ => installClosed ca shut n i⟩
  refine ⟨s,cs,fun v hv => ?_⟩
  obtain ⟨u,w,hi,hk⟩ := (Vector.survivor _).mp hv
  change encodedBit _ _ _ v.j _ v.l _ ↔ _
  rw [u,w]
  exact (f _ _ (input ..) (input ..)).trans (k _ _ hi hk)

end FrontierResearch.Simple81.Tape

namespace FrontierResearch.Simple81.Vector
open T Information

/-- Three fixed η-free deeds together isolate the reference among
all vectors of natural numbers. No depth bound is needed. -/
theorem isolate {n c} (hc : Markers (n+2) c) :
    ∃ s t u, CleanDeed s ∧ CleanDeed t ∧ CleanDeed u ∧ ∀ v : Vector,
      (v.accepts n c s ∧ v.accepts n c t ∧ v.accepts n c u ↔ v = reference) := by
  obtain ⟨s,t,cs,ct,f,g⟩ := tests hc reference
  obtain ⟨u,cu,k⟩ := Tape.deed hc (j:=0) (by decide)
  refine ⟨s,t,u,cs,ct,cu,fun v => ?_⟩
  rw [f,g]
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨i,j,l,m⟩ := v
    obtain ⟨e,p,_⟩ := (survivor _).mp ⟨a,b⟩
    obtain ⟨q,r⟩ := (k _ ⟨a,b⟩).mp h
    simp only at e p q r
    simp only [q,e,p,r,reference]
  · rintro rfl
    exact ⟨rfl,rfl,(k _ ⟨rfl,rfl⟩).mpr ⟨rfl,rfl⟩⟩

theorem forward {n c} (hc : Markers (n+2) c) {v : Vector} (ne : v ≠ reference) :
    separates n c reference v := by
  obtain ⟨s,t,u,cs,ct,cu,f⟩ := isolate hc
  obtain ⟨a,b,d⟩ := (f reference).mpr rfl
  by_cases h : v.accepts n c s
  · by_cases j : v.accepts n c t
    · exact ⟨u,cu,d,fun p => ne ((f v).mp ⟨h,j,p⟩)⟩
    · exact ⟨t,ct,b,j⟩
  · exact ⟨s,cs,a,h⟩

end FrontierResearch.Simple81.Vector
