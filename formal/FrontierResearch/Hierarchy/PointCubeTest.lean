import FrontierResearch.Hierarchy.PointRebuild

/-! A single rigid output, with independently testable comparisons at
every numeral. The public test receives only the numeral and output. -/
namespace FrontierResearch.Hierarchy.Binary
open T Budget Program Realizers Rows Trace
local infixl:72 " ⬝ " => T.ap

theorem hiddenKernel (c a b l r) :
    hidden c a b ≈β hidden c l r ↔ a ≈β l ∧ b ≈β r := by
  unfold hidden
  rw [stateKernel]
  exact ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,fun _ _ => .refl _⟩⟩

theorem lastEntry {x y p q} (h : tuple x y ≈β tuple p q) : y ≈β q :=
  (seePair 1 x y).conv.symm.trans ((h.app (.refl _)).trans (seePair 1 p q).conv)

theorem returnTest (c i a b) :
    hidden c a b ≈β move c i (hidden c a b) ↔ a ⬝ num i ≈β b ⬝ num i := by
  refine ⟨fun e => ?_,equalAt c⟩
  have p := (present c a b (i+1)).symm.trans (e.trans (atNext ..))
  have h := ((stateKernel ..).mp p).2.2 zero (zeroBelow _)
  rw [transpose,zero_add,savedStep,savedStep] at h
  simpa only [zero,bit,decide_true,ite_true,Bool.false_eq_true,ite_false] using
    (lastEntry h).symm

theorem usingTester {c : Controller} {t : T}
    (p : ∀ i x, t ⬝ num i ⬝ x ≈β move c i x) (i a b) :
    machine c ⬝ a ⬝ b ≈β t ⬝ num i ⬝ (machine c ⬝ a ⬝ b) ↔
      a ⬝ num i ≈β b ⬝ num i := by
  have e := machineRun c a b
  rw [changeSides e (((Conv.refl _).app e).trans (p i _)),returnTest]

theorem independent :
    ∃ s t, Closed s ∧ Closed t ∧
      (∀ a b, Rigid (s ⬝ a ⬝ b)) ∧ (∀ i x, Rigid (t ⬝ num i ⬝ x)) ∧
      (∀ a b l r, s ⬝ a ⬝ b ≈β s ⬝ l ⬝ r ↔ a ≈β l ∧ b ≈β r) ∧
      (∀ i a b, s ⬝ a ⬝ b ≈β t ⬝ num i ⬝ (s ⬝ a ⬝ b) ↔
        a ⬝ num i ≈β b ⬝ num i) := by
  obtain ⟨c⟩ := supplied
  obtain ⟨t,k,d⟩ := tester c
  refine ⟨machine c,t,machineClosed c,k,?_,?_,?_,usingTester d⟩
  · intro a b
    obtain ⟨p,h⟩ := hiddenExposes c a b
    exact exposedRigid ⟨p,(machineRun ..).trans h⟩
  · intro i x
    obtain ⟨p,h⟩ := moveExposes c i x
    exact exposedRigid ⟨p,(d ..).trans h⟩
  · intro a b l r
    rw [changeSides (machineRun ..) (machineRun ..),hiddenKernel]

end FrontierResearch.Hierarchy.Binary
