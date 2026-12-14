import FrontierResearch.Hierarchy.PointMovement

/-! Hidden programs can be raised to any finite level. We will use
level i+1 separately for each test i. -/
namespace FrontierResearch.Hierarchy.Binary
open T Budget Program Realizers Rows Trace
local infixl:72 " ⬝ " => T.ap
variable (c : Controller)

def saved (a b : T) : Nat → Data
  | 0 => fun _ => ident
  | m+1 => transpose (extend m a b (saved a b m) zero) (bit m)

theorem present (a b m) : hidden c a b ≈β Y c m a b (saved a b m) := by
  induction m with
  | zero => exact .refl _
  | succ m ih => exact ih.trans (stepUp ..)

theorem atNext (i a b) : move c i (hidden c a b) ≈β
    Y c (i+1) a b (transpose (saved a b (i+1)) (bit i)) :=
  (moveCongr c i (present c a b (i+1))).trans
    (stateAction c (i+1) a b i (Nat.lt_succ_self _) _)

theorem savedStep (i a b g) : saved a b (i+1) g =
    tuple (saved a b i (clip i g)) ((if g i then a else b) ⬝ num i) := by
  rw [saved,transpose,extend,entry,clippedAdd,clipBit,add_zero,add_zero]
  cases e : g i <;> simp [add,e,bit]

theorem equalAt {i a b} (e : a ⬝ num i ≈β b ⬝ num i) :
    hidden c a b ≈β move c i (hidden c a b) := by
  apply (present c a b (i+1)).trans
  apply Conv.trans _ (atNext ..).symm
  apply stateCongr c (.refl _) (.refl _)
  intro g _
  rw [transpose,savedStep,savedStep,clippedAdd,clipBit,add_zero]
  apply tupleCongr (.refl _)
  cases d : g i <;> simp [add,bit,d,e,e.symm]

theorem exposes (n f) : ∃ p, Q c n f ≈β tag 0 ⬝ p := by
  induction n generalizing f with
  | zero => exact ⟨_,unfoldQ ..⟩
  | succ n ih =>
    have k := unfoldQ c (n+1) f
    rw [expand] at k
    obtain ⟨_,p⟩ := ih _
    exact ⟨_,k.trans p⟩

theorem moveExposes (n x) : ∃ p, move c n x ≈β tag 0 ⬝ p := exposes c _ _

theorem hiddenExposes (a b) : ∃ p, hidden c a b ≈β tag 0 ⬝ p := by
  have h := unfoldY c 0 a b (fun _ => ident)
  obtain ⟨_,p⟩ := exposes c 0 (fun g => Y c 1 a b (extend 0 a b (fun _ => ident) g))
  exact ⟨_,h.trans p⟩

theorem exposedRigid {x} (e : ∃ p, x ≈β tag 0 ⬝ p) : Rigid x := by
  obtain ⟨p,h⟩ := e
  exact fun _ k => rigidApp (rigidApp rigidLoop _) _ _ (h.symm.trans k)

end FrontierResearch.Hierarchy.Binary
