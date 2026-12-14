import FrontierResearch.Hierarchy.PointLaunch

/-! The operations act as bit translations at sufficiently large
commands. No commutation law on arbitrary operands is assumed. -/
namespace FrontierResearch.Hierarchy.Binary
open T Budget Program Realizers Rows Trace
local infixl:72 " ⬝ " => T.ap
variable (c : Controller)

@[simp] theorem transposeZero (f) : transpose f zero = f := by
  funext h; simp [transpose]

theorem transposeTwice (f g h) : transpose (transpose f g) h = transpose f (add h g) := by
  funext k
  simp only [transpose,add_assoc]

def Acts (m : Nat) (A : Data → T) :=
  ∀ i, i < m → ∀ f, move c i (A f) ≈β A (transpose f (bit i))

theorem allBits {m A} (a : Acts c m A) (g f) :
    batch c m g (A f) ≈β A (transpose f (clip m g)) := by
  induction m with
  | zero => rw [clipZero,transposeZero]; exact .refl _
  | succ m ih =>
    have e := ih fun i p => a i (by omega)
    rw [batchNext,clipNext]
    split
    · apply (moveCongr c _ e).trans
      rw [add_comm,← transposeTwice]
      exact a m (Nat.lt_succ_self _) _
    · exact e

theorem boxAction (m) : Acts c m (Q c m) := by
  induction m with
  | zero => exact fun i e => (Nat.not_lt_zero _ e).elim
  | succ m ih =>
    have prev : Acts c m (Q c (m+1)) := by
      intro i j f
      apply (moveCongr c _ (unfoldQ c _ f)).trans
      apply Conv.trans _ (unfoldQ ..).symm
      rw [expand,expand]
      apply (ih i j _).trans
      apply boxCongr
      intro g _
      unfold transpose
      have p (h) : add h (add (add g (bit i)) (bit m)) =
          add (add h (add g (bit m))) (bit i) := by
        rw [exchange g,add_assoc h]
      simp only [p]
      exact .refl _
    intro i j f
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j) with rfl|p
    · apply Conv.trans _ (unfoldQ ..).symm
      rw [expand]
      apply boxCongr
      intro g u
      rw [transposeTwice,twice]
      simpa only [u.clipped] using allBits c prev g f
    · exact prev i p f

theorem extendOld (m i) (a b f g) :
    extend m a b f (add g (bit i)) = extend m a b (transpose f (bit i)) g := by
  funext h
  simp only [extend,transpose,add_assoc]

theorem stateAction (m a b) : Acts c m (Y c m a b) := by
  intro i p f
  apply (moveCongr c _ (unfoldY c _ a b f)).trans
  apply Conv.trans _ (unfoldY ..).symm
  apply (boxAction c m i p _).trans
  apply boxCongr
  intro g _
  dsimp only [transpose]
  rw [extendOld m i]
  exact .refl _

theorem extendDeck {m} {g} (u : Below m g) (a b f) :
    transpose (extend m a b f zero) g = extend m a b f g := by
  funext h
  simp [transpose,extend,entry,clippedAdd,u.clipped,add,u m (Nat.le_refl _)]

theorem stepUp (m a b f) :
    Y c m a b f ≈β Y c (m+1) a b (transpose (extend m a b f zero) (bit m)) := by
  have s : Acts c m (Y c (m+1) a b) :=
    fun i p => stateAction c _ _ _ i (by omega)
  apply (unfoldY ..).trans
  apply Conv.trans _ (stateAction c (m+1) a b m (Nat.lt_succ_self _) _)
  apply boxCongr
  intro g u
  have q := allBits c s g (extend m a b f zero)
  rw [u.clipped,extendDeck u] at q
  exact q.symm

end FrontierResearch.Hierarchy.Binary
