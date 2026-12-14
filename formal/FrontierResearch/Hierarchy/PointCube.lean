import FrontierResearch.Hierarchy.PointRotor
import FrontierResearch.Filter

/-! Bit vectors of bounded support. The bound counts coordinates,
so the set at dimension zero consists of the zero vector. -/
namespace FrontierResearch.Hierarchy.Binary

abbrev Bits := Nat → Bool

def zero : Bits := fun _ => false
def add (x y : Bits) : Bits := fun i => x i ^^ y i
def bit (i : Nat) : Bits := fun j => decide (i = j)
def clip (n : Nat) (g : Bits) : Bits := fun j => if j < n then g j else false
def Below (n : Nat) (g : Bits) := ∀ i, n ≤ i → g i = false

variable {n m : Nat} {g h : Bits}

theorem zeroBelow (n) : Below n zero := fun _ _ => rfl

theorem bitBelow {i} (e : i < n) : Below n (bit i) := by
  intro j b
  simp [bit,show i ≠ j by omega]

theorem Below.raise (p : Below n g) (e : n ≤ m) : Below m g :=
  fun i j => p i (Nat.le_trans e j)

theorem Below.added (p : Below n g) (q : Below n h) : Below n (add g h) := by
  intro i e
  simp [add,p i e,q i e]

theorem Below.flip (p : Below n g) : Below (n+1) (add g (bit n)) :=
  (p.raise (Nat.le_succ _)).added (bitBelow (Nat.lt_succ_self _))

theorem clipBelow (n g) : Below n (clip n g) := by
  intro j e
  simp [clip,Nat.not_lt.mpr e]

@[simp] theorem add_zero (g) : add g zero = g := by funext j; simp [add,zero]
@[simp] theorem zero_add (g) : add zero g = g := by funext j; simp [add,zero]
@[simp] theorem add_self (g) : add g g = zero := by funext j; simp [add,zero]

theorem add_comm (g h) : add g h = add h g := by
  funext j
  exact Bool.xor_comm ..

theorem add_assoc (g h k) : add (add g h) k = add g (add h k) := by
  funext j
  exact Bool.xor_assoc ..

theorem exchange (g h k) : add (add g h) k = add (add g k) h := by
  rw [add_assoc,add_comm h,← add_assoc]

@[simp] theorem twice (g h) : add (add g h) h = g := by rw [add_assoc,add_self,add_zero]

theorem Below.clipped (p : Below n g) : clip n g = g := by
  funext i
  unfold clip
  split
  · rfl
  · exact (p i (by omega)).symm

theorem clipZero (g) : clip 0 g = zero := by funext i; simp [clip,zero]

theorem clipNext (n g) :
    clip (n+1) g = if g n then add (clip n g) (bit n) else clip n g := by
  funext i
  by_cases e : n = i
  · subst i; cases c : g n <;> simp [clip,bit,add,c]
  · have h : i < n+1 ↔ i < n := by omega
    cases g n <;> simp [clip,bit,add,h,e]

theorem clippedAdd (n g h) : clip n (add g h) = add (clip n g) (clip n h) := by
  funext j
  by_cases p : j < n <;> simp [clip,add,p]

@[simp] theorem clipBit (n) : clip n (bit n) = zero := by
  funext j
  by_cases h : j < n
  · simp [clip,bit,zero,h,show n ≠ j by omega]
  · simp [clip,zero,h]

theorem Below.left (p : Below (n+1) g) (a : g n = false) : Below n g := by
  intro j e
  rcases Nat.eq_or_lt_of_le e with rfl|h
  · exact a
  · exact p j h

theorem Below.right (p : Below (n+1) g) (a : g n = true) : Below n (add g (bit n)) :=
  (p.added (bitBelow (Nat.lt_succ_self _))).left (by simp [add,bit,a])

end FrontierResearch.Hierarchy.Binary
