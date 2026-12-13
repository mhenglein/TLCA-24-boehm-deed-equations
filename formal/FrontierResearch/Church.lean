import FrontierResearch.Criteria

/-! The usual Church numeral one contains an eta redex. Decode numerals
by cycling through projections, without changing equality to beta-eta. -/
namespace FrontierResearch.Church
open T
local infixl:72 " ⬝ " => T.ap

@[simp] def times (f x : T) : Nat → T
  | 0 => x
  | k+1 => f ⬝ times f x k

def numeral (k : Nat) := lam (lam (times (v 1) (v 0) k))

/-- The first argument has index m-1, hence its marker is numeral one. -/
def sequence (m : Nat) : Env := fun i => numeral (m-i)

theorem oneNotClean : ¬ EtaFree (numeral 1) := fun h => h.1.2 (v 0) rfl

theorem regular (k) : Closed (numeral k) ∧ Normal (numeral k) := by
  change Scope 2 (times (v 1) (v 0) k) ∧ Normal (times (v 1) (v 0) k)
  induction k with
  | zero => exact ⟨by simp,trivial⟩
  | succ k ih => exact ⟨⟨by simp,ih.1⟩,by simp [Head],trivial,ih.2⟩

theorem run (k f x) : numeral k ⬝ f ⬝ x ≈β times f x k := by
  let a : Env := push x (push f v)
  have step : ∀ k, sub a (times (v 1) (v 0) k) = times f x k := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [times,sub,ih]; rfl
  have e := full 2 (times (v 1) (v 0) k) a
  change numeral k ⬝ f ⬝ x ≈β sub a (times (v 1) (v 0) k) at e
  rw [step] at e
  exact e

/-- Rotate the index of the last argument to the first, the others down one. -/
def turn (m : Nat) : Nat → Nat
  | 0 => m - 1
  | i+1 => i

def rotate (m : Nat) := table m (fun i => markers m (turn m i))
def start (m : Nat) := markers m 0
def decode (m : Nat) := lam (v 0 ⬝ rotate m ⬝ start m)

theorem rotateClosed (m) : Closed (rotate m) := by
  apply tableScope
  intro i hi
  apply selectorClosed
  cases i <;> simp [turn] <;> omega

theorem cycle {m} (hm : 0 < m) (k : Nat) (hk : k+1 ≤ m) :
    times (rotate m) (start m) (k+1) ≈β markers m (m-(k+1)) := by
  have step (i) (hi : i < m) :
      rotate m ⬝ markers m i ≈β markers m (turn m i) :=
    dispatch m (fun j => markers m (turn m j)) i hi
  induction k with
  | zero => exact step 0 hm
  | succ k ih =>
    have e := (Conv.refl (rotate m)).app (ih (by omega))
    have index : turn m (m-(k+1)) = m-(k+2) := by
      rw [show m-(k+1) = (m-(k+2))+1 by omega,turn]
    exact e.trans (index ▸ step (m-(k+1)) (by omega))

theorem reads {m} (hm : 0 < m) :
    Closed (decode m) ∧ Reads m (sequence m) (decode m) (markers m) := by
  have a := rotateClosed m
  have b : Closed (start m) := selectorClosed hm
  constructor
  · have lift {t} (h : Closed t) : Scope 1 t := by
      rw [← fixedRen h Nat.succ]
      exact scopeRen h (by intros; omega)
    exact ⟨⟨Nat.zero_lt_succ _,lift a⟩,lift b⟩
  intro i hi
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,fixed a,fixed b,one]
  refine (run (m-i) _ _).trans ?_
  have z := cycle hm (m-i-1) (by omega)
  rw [show m-i-1+1 = m-i by omega,show m-(m-i)=i by omega] at z
  exact z

/-- The one-based Church sequence meets the same interface as the
classical distinct closed beta-eta normal family, including at arity one. -/
theorem admissible (m) : Markers m (sequence m) := by
  have witness : ∃ d, Closed d ∧ Reads m (sequence m) d (markers m) := by
    cases m with
    | zero => exact ⟨ident,by simp [Closed,ident],fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ n => exact ⟨_,reads (Nat.zero_lt_succ n)⟩
  refine ⟨fun i _ => (regular _).1,fun i _ => (regular _).2,.inr witness,?_⟩
  obtain ⟨d,_,h⟩ := witness
  intro i j hi hj same
  have e := h i hi
  rw [same] at e
  exact (selectors m).distinct _ _ hi hj
    (uniqueNF ((selectors m).nf _ hi) ((selectors m).nf _ hj) (e.symm.trans (h j hj)))

theorem unary : Closed (decode 1) ∧ decode 1 ⬝ numeral 1 ≈β ident := by
  obtain ⟨c,h⟩ := reads (m:=1) (by decide)
  exact ⟨c,h 0 (by decide)⟩

end FrontierResearch.Church
