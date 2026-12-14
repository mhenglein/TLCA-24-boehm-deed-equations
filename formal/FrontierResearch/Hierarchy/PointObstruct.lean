import FrontierResearch.Hierarchy.PointAccept

/-! A positive and a negative original bit. Any separation, in
either direction, needs a rigid last reading and a constant first
reading whose output violates diagonal reflection. -/
namespace FrontierResearch.Hierarchy.Diagonal
open T Rows Trace Plotkin Candidate
local infixl:72 " ⬝ " => T.ap

variable {a b s : T} {c : Env} {n : Nat}

theorem literal (p r) :
    subject ⬝ p ⬝ p ⬝ r ⬝ ident ≈β subject ⬝ p ⬝ p ⬝ r ⬝ lam ident ↔
      AllowedAt p p r :=
  (changeSides (compute ..) (compute ..)).trans (answer ..)

theorem tests (p r) : Test ignore p r ↔ AllowedAt p p r := by
  have h (t) := ((((runIgnore ident).app (.refl p)).app (.refl p)).app (.refl r)).app (.refl t)
  exact (changeSides (h ident) (h (lam ident))).trans (literal ..)

theorem sharp :
    Test ignore (v 0) (v 0 ⬝ v 0) ∧ ¬ Test ignore (v 0) (v 1) ∧
      Test ignore (eta (v 0)) (v 1) := by
  refine ⟨(tests ..).mpr (.inr (.refl _)),fun h => ?_,(tests ..).mpr (.inl (etaLam _).symm)⟩
  exact Reuse.appVar (rigidVar _) (((tests ..).mp h).resolve_left (rigidVar _ _))

theorem firstYes : Needs ignore := by
  unfold Needs guard wk
  rw [fixedRen cIgnore]
  exact ((runIgnore (v 0)).trans (runIgnore ident).symm).abs

theorem separates (n) :
    Solves (wrap (n+2) (side n false false)) (wrap (n+2) (side n false true)) ignore ∧
    ¬ Solves (wrap (n+2) (side n true false)) (wrap (n+2) (side n true true)) ignore := by
  rw [original cIgnore,original cIgnore,bitIff (rigidVar 0),bitIff (rigidVar 0),
    show wk ignore = ignore from fixedRen cIgnore _,tests,tests]
  refine ⟨⟨firstYes,.inr (.refl _)⟩,fun h => ?_⟩
  have r := rigidApp (rigidVar 0) (v 1)
  have e := (cancel r r (h.2.resolve_left (r _))).2
  exact rigidVar 1 _ (cancel (rigidVar 0) (rigidVar 0) e).2

theorem forceConstant (ca : Closed a) (h : Needs a) : a ≈β lam (a ⬝ ident) := by
  have e : eta a ≈β lam (a ⬝ ident) := by
    unfold Needs guard at h
    unfold eta wk at *
    rw [fixedRen ca] at *
    exact h
  by_cases j : ∃ p, a ≈β lam p
  · obtain ⟨p,g⟩ := j
    exact g.trans ((etaLam p).symm.trans ((etaCongr g).symm.trans e))
  · have r : Rigid a := fun p g => j ⟨p,g⟩
    have f := (wrap_iff 1 _ _).mp e
    change wk a ⬝ v 0 ≈β a ⬝ ident at f
    rw [show wk a = a from fixedRen ca _] at f
    exact (rigidVar 0 _ (cancel r r f).2).elim

def Breaks (a b : T) := Rigid b ∧ a ≈β lam (a ⬝ ident) ∧
    Test a (v 0) (v 0 ⬝ v 0) ∧ ¬ Test a (v 0) (v 1)

theorem necessary (ca : Closed a) (diff : ¬ (Bit a b false ↔ Bit a b true)) : Breaks a b := by
  have r : Rigid b := fun p e => diff (sameAtLambda a ⟨p,e⟩)
  obtain ⟨i,h⟩ : ∃ i, Bit a b i := by
    by_cases e : Bit a b false
    · exact ⟨_,e⟩
    · exact ⟨true,Classical.byContradiction fun g => diff ⟨fun h => (e h).elim,fun h => (g h).elim⟩⟩
  refine ⟨r,forceConstant ca ((bitIff r _ _).mp h).1,diagonal r h,fun g => diff ?_⟩
  apply coincide ca
  intro _ p u
  have j := g.inst (push p (one u))
  simp only [lhs,sub,fixed ca] at j
  exact j

theorem Breaks.fails (h : Breaks a b) : ¬ Rule a :=
  fun y => h.2.2.2 (y h.2.2.1 _ _)

end FrontierResearch.Hierarchy.Diagonal
