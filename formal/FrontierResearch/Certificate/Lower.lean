import FrontierResearch.Existence.Certificates

/-! A one-bit negative certificate would have to be constant on the
edges of the solvability graph. This graph has radius at most two. -/
namespace FrontierResearch.Negative
open T Diagram Probe Rows Existence Universal Trace
local infixl:72 " ⬝ " => T.ap

def Domain (m : Nat) (p q : T) := CleanInput m p ∧ CleanInput m q

def bridge (n : Nat) (p : T) := v n ⬝ p ⬝ p

theorem root (n : Nat) : CleanInput (n+1) (v n) := by
  refine ⟨by simp [Input,Neutral,Head],(countZero _).mp ?_⟩
  rw [countWrap (by rfl)]
  rfl

theorem path {n p} (h : CleanInput (n+1) p) :
    CleanInput (n+1) (bridge n p) ∧
    HasSolution (n+1) p (bridge n p) ∧
    HasSolution (n+1) (bridge n p) (v n) := by
  have z : rootEta (bridge n p) = 0 := by
    apply (rootZero _).mpr
    intro f e
    unfold bridge at e
    obtain ⟨g,rfl⟩ := ap.inj e
    cases f with
    | ap f t => cases t <;> simp [wk] at g
    | _ => contradiction
  refine ⟨⟨⟨⟨⟨Nat.lt_succ_self _,h.1.1⟩,h.1.1⟩,by simp [bridge,Head],
    by simp [bridge,Head,h.1.2.2]⟩,(countZero _).mp ?_⟩,?_,?_⟩
  · rw [countWrap z]
    simp [bridge,(countZero _).mpr h.body.2]
  · have ck : Closed konst := by simp [Closed,konst]
    refine ⟨konst,ck,originalRow.mpr ?_⟩
    let u := sub (row n konst) p
    rw [bridge,sub,sub,sub,first ck]
    exact (full 2 (v 1) (push u (one u))).symm
  · obtain ⟨x,cx,_,a⟩ := exampleAbsorbs
    refine ⟨x,cx,originalRow.mpr ?_⟩
    simp only [bridge,sub,first cx]
    exact ((a _).app (.refl _)).trans (a _)

/-- Any one answer, even at an open test, occurs on a solvable pair. -/
theorem mimic {n p q} (h : Domain (n+1) p q) (c : Env) (s : T) :
    ∃ u w, Domain (n+1) u w ∧ HasSolution (n+1) u w ∧
      (oracle c p q s ↔ oracle c u w s) := by
  by_cases e : oracle c p q s
  · exact ⟨p,p,⟨h.1,h.1⟩,⟨ident,by simp [Closed,ident],.refl _⟩,iff_of_true e (.refl _)⟩
  apply Classical.byContradiction
  intro bad
  have edge {u w} (a : Domain (n+1) u w) (b : HasSolution (n+1) u w) : oracle c u w s :=
    Classical.byContradiction fun d => bad ⟨u,w,a,b,iff_of_false e d⟩
  have join {u} (a : CleanInput (n+1) u) : oracle c u (v n) s := by
    obtain ⟨t,f,g⟩ := path a
    exact Conv.trans (edge ⟨a,t⟩ f) (edge ⟨t,root n⟩ g)
  exact e (Conv.trans (join h.1) (Conv.symm (join h.2)))

def Forces (m : Nat) (c : Env) (p q : T) (ss : List T) :=
  ∀ u w, Domain m u w → Short (oracle c p q) (oracle c u w) ss →
    (HasSolution m p q ↔ HasSolution m u w)

theorem lower {n p q c ss} (h : Domain (n+1) p q) (no : ¬ HasSolution (n+1) p q)
    (f : Forces (n+1) c p q ss) : 2 ≤ ss.length := by
  cases ss with
  | nil =>
    exact (no ((f p p ⟨h.1,h.1⟩ (by simp [Short])).mpr
      ⟨ident,by simp [Closed,ident],.refl _⟩)).elim
  | cons s rest =>
    cases rest with
    | nil =>
      obtain ⟨u,w,d,g,e⟩ := mimic h c s
      exact (no ((f _ _ d (by simpa [Short] using fun (_ : Closed s) => e)).mpr g)).elim
    | cons => simp

end FrontierResearch.Negative
