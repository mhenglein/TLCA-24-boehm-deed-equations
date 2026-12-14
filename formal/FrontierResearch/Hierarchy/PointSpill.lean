import FrontierResearch.Hierarchy.PointObstruct
import FrontierResearch.Hierarchy.PointCriterion

/-! A sufficient set of probes must go outside both protected
reader grammars on one fixed pair of actual equations. -/
namespace FrontierResearch.Hierarchy.Diagonal
open T Rows Candidate
local infixl:72 " ⬝ " => T.ap

def Original (n : Nat) (i : Bool) (a : T) :=
  Solves (wrap (n+2) (side n i false)) (wrap (n+2) (side n i true)) a

def Encoded (n : Nat) (c : Env) (i : Bool) (s : T) :=
  Solves (normalized c (side n i false)) (normalized c (side n i true)) s

variable {n : Nat} {c : Env} {s : T}

theorem raw (hc : Markers (n+2) c) (i s) :
    Enc (n+2) c (side n i false) (side n i true) s ↔ Encoded n c i s :=
  Diagram.codes hc (input ..) (input ..) _

theorem reads (hc : Markers (n+2) c) (i s) :
    Encoded n c i s ↔ Bit (s ⬝ c (n+1)) (s ⬝ c 0) i := by
  rw [Encoded,Universal.deedRow (input ..) (input ..) hc,sideSub,sideSub]
  rfl

theorem required (hc : Markers (n+2) c) (cs : Closed s)
    (diff : ¬ (Encoded n c false s ↔ Encoded n c true s)) :
    Breaks (s ⬝ c (n+1)) (s ⬝ c 0) := by
  rw [reads hc,reads hc] at diff
  exact necessary ⟨cs,hc.closed _ (by omega)⟩ diff

theorem witness (hc : Markers (n+2) c) :
    Contexts.Simple ignore ∧ Point Closed (n+2) c ignore ∧
    Original n false ignore ∧ ¬ Original n true ignore ∧
    ∃ d, Information.CleanDeed d ∧ d ⬝ c (n+1) ≈β ignore ∧
      Encoded n c false d ∧ ¬ Encoded n c true d := by
  have h := recovers cIgnore .start hc
  have j := (Contexts.simpleIff cIgnore).mp (Contexts.twoTests hc cIgnore h)
  obtain ⟨d,g,f,e⟩ := exactDeed cIgnore .start hc
  obtain ⟨u,w⟩ := separates n
  exact ⟨j,h,u,w,d,g,e,(f _ _ (input ..) (input ..)).mp u,
    fun a => w ((f _ _ (input ..) (input ..)).mpr a)⟩

theorem obstruction (hc : Markers (n+2) c) {D : T → Prop} (closedD : ∀ s, D s → Closed s)
    (h : Point D (n+2) c ignore) :
    ∃ s, D s ∧ Breaks (s ⬝ c (n+1)) (s ⬝ c 0) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨u,w⟩ := separates n
  refine w ((h _ _ _ _ (input n false false) (input n false true)
    (input n true false) (input n true true) ?_).mp u)
  intro s cs
  exact Classical.byContradiction fun j => no ⟨s,cs,required hc (closedD s cs) j⟩

theorem smaller {a b} (ca : Closed a) (e : Bit a b true) : Bit a b false := by
  by_cases h : ∃ p, b ≈β lam p
  · exact (sameAtLambda a h).mpr e
  · have r : Rigid b := fun p j => h ⟨p,j⟩
    refine (bitIff r _ _).mpr ⟨((bitIff r _ _).mp e).1,?_⟩
    rw [show Trace.wk a = a from fixedRen ca _]
    have k := (diagonal r e).inst (one (v 0 ⬝ Trace.wk b))
    simp only [lhs,sub,fixed ca] at k
    exact k

theorem strict (hc : Markers (n+2) c) :
    (∀ s, Closed s → Encoded n c true s → Encoded n c false s) ∧
    (∃ d, Information.CleanDeed d ∧ Encoded n c false d ∧ ¬ Encoded n c true d) := by
  obtain ⟨_,_,_,_,d,g,_,a,b⟩ := witness hc
  refine ⟨fun s cs h => ?_,d,g,a,b⟩
  exact (reads hc _ s).mpr (smaller ⟨cs,hc.closed _ (by omega)⟩ ((reads hc _ s).mp h))

end FrontierResearch.Hierarchy.Diagonal
