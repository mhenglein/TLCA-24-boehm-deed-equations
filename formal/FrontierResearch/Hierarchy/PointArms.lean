import FrontierResearch.Hierarchy.PointComparison
import FrontierResearch.Hierarchy.PointMerge

/-! A single head acts on two arguments of the form λu v.t(v).
If it has a rigid application, its uses on these arguments admit
three cases. No assumption on termination of its body is needed. -/
namespace FrontierResearch.Hierarchy.OneName
open T Plotkin Rows Probe Trace
local infixl:72 " ⬝ " => T.ap

def ignore (t : T) := lam (wk t)

theorem subIgnore (σ t) : sub σ (ignore t) = ignore (sub σ t) := by
  rw [ignore,sub,throughWk]
  rfl

theorem discard (t x) : ignore t ⬝ x ≈β t := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [dropWk]
  exact .refl _

def ReadsOne (b : T) := ∀ t, b ⬝ ignore t ≈β t

def Holds (b : T) := ∀ t x, b ⬝ ignore t ⬝ x ≈β t

def Stops (b : T) :=
  ∀ t, (∀ x, Rigid (t ⬝ x)) → Rigid (b ⬝ ignore t)

/-- A variable spine at the first slot distinguishes zero, one and
at least two operands. Only one operand gives access to the test. -/
theorem casesOf {b r} (h : Rigid (b ⬝ r)) : Stops b ∨ Holds b ∨ ReadsOne b := by
  by_cases f : ∃ p, b ≈β lam p
  · obtain ⟨p,e⟩ := f
    have run (z) : b ⬝ z ≈β sub (one z) p :=
      (e.app (.refl z)).trans (Par.beta (idle _) (idle _)).conv
    have rp : Rigid p := by
      intro q l
      exact h _ ((run r).trans (l.inst (one r)))
    by_cases g : ∀ z, Rigid (sub (one z) p)
    · exact .inl (fun t _ => transport (run _) (g _))
    obtain ⟨z,w⟩ := Classical.not_forall.mp g
    obtain ⟨i,xs,j⟩ := changes rp w
    have head (u) : b ⬝ u ≈β stack (one u i) (xs.map (sub (one u))) := by
      have a := (run u).trans (j.inst (one u))
      rw [stackMap] at a
      exact a
    cases i with
    | succ i => exact .inl (fun t _ => transport (head _) (stackRigid (rigidVar i) _))
    | zero =>
      cases xs with
      | nil => exact .inr (.inl (fun t x => ((head _).app (.refl x)).trans (discard t x)))
      | cons u xs =>
        cases xs with
        | nil => exact .inr (.inr (fun t => (head _).trans (discard t _)))
        | cons v vs =>
          left
          intro t l
          apply transport (head _)
          exact stackRigid (transport ((discard t _).app (.refl _)) (l _)) _
  · have a : Rigid b := fun p j => f ⟨p,j⟩
    exact .inl (fun _ _ => rigidApp a _)

end FrontierResearch.Hierarchy.OneName
