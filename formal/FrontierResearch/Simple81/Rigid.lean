import FrontierResearch.Simple81.Shift

/-! C198. Choose the positive row before the four depths. The same
formula also tests equality of the inner digits when p = q. -/
namespace FrontierResearch.Simple81
open T Rows Hierarchy.Merge
local infixl:72 " ⬝ " => T.ap

def Implements (f : T → T → T → T) (a : T) :=
  ∀ x y z, a ⬝ x ⬝ y ⬝ z ≈β f x y z

theorem realizeThree (f : T → T → T → T)
    (h : ∀ σ x y z, sub σ (f x y z) = f (sub σ x) (sub σ y) (sub σ z)) :
    ∃ a, Closed a ∧ Implements f a := by
  refine ⟨wrap 3 (f (v 2) (v 1) (v 0)),?_,?_⟩
  · have j := Commands.substituted (n:=3)
      (σ:=fun i => if i < 3 then v i else v 0) (by intro i; split <;> simp_all)
      (f (v 2) (v 1) (v 0))
    rw [h] at j
    exact (scopeWrap ..).mpr j
  · intro x y z
    have j := full 3 (f (v 2) (v 1) (v 0)) (push z (push y (one x)))
    rw [h] at j
    exact j

theorem Implements.swap {a f} (h : Implements f a) (k : ∀ x y z, f x y z ≈β f z y x) :
    swapTest false a ≈β swapTest true a :=
  (changeSides (h ..) (h ..)).mpr (k ..)

namespace Shift

def mark (p q x) := merge (value q loop) (value q (loop ⬝ datum p)) (value q x)
def hit (p q i) := mark p q (v 0 ⬝ datum i)
def probe (p q x y z) := Orbit.bag (mark p q x) (mark p q (y ⬝ datum p)) (mark p q z)

theorem subMark (s p q x) : sub s (mark p q x) = mark p q (sub s x) := by
  simp only [mark,subMerge,subValue,sub,fixed (datumClosed p),Plotkin.fixedLoop]

theorem subProbe (s p q x y z) :
    sub s (probe p q x y z) = probe p q (sub s x) (sub s y) (sub s z) := by
  simp only [probe,Orbit.subBag,subMark,sub,fixed (datumClosed p)]

theorem closedValue {x} (a : Closed x) (q) : Closed (value q x) :=
  shutOfFixed (by intro s; rw [subValue,fixed a])

theorem loopClosed : Closed loop := by simp [Closed,loop,delta]

theorem closedApplied (p) : Closed (loop ⬝ datum p) := ⟨loopClosed,datumClosed _⟩

theorem hitIff (p q i j) : hit p q i ≈β hit p q j ↔ i = j := by
  constructor
  · intro h
    rcases (mergeIff ..).mp h with j|⟨j,_⟩|⟨j,_⟩
    · exact (visible j).2
    · exact (packetApart (closedValue loopClosed _) j).elim
    · exact (packetApart (closedValue (closedApplied p) q) j).elim
  · rintro rfl; exact .refl _

theorem apart (p q i) : ¬mark p q loop ≈β hit p q i := by
  intro h
  rcases (mergeIff ..).mp h.symm with j|⟨j,_⟩|⟨j,_⟩
  · exact packetApart (closedValue loopClosed _) j
  · exact packetApart (closedValue loopClosed _) j
  · exact packetApart (closedValue (closedApplied p) q) j

theorem left {p q a} (h : Implements (probe p q) a) (i j) :
    test false i j a loop ≈β Orbit.bag (hit p q q) (mark p q loop) (hit p q j) := by
  apply Conv.trans (h ..)
  apply Orbit.bagCongr
  · exact congrData _ _ (advance ..)
  · exact (congrData _ _ (forgetApp ..)).trans (identify ..).symm
  · exact .refl _

theorem right {p q a} (h : Implements (probe p q) a) (k l) :
    test true k l a loop ≈β Orbit.bag (mark p q loop) (hit p q p) (hit p q l) :=
  (h ..).trans (Orbit.bagCongr (congrData _ _ (forget ..)) (.refl _) (.refl _))

/-- One order-zero row per target. The disjunct with p = q describes
the diagonal, not a test of equality to that particular repeated digit. -/
theorem target (p q : Nat) :
    ∃ a, Closed a ∧ ∀ i j k l, Laws a loop i j k l ↔
      (j = p ∧ l = q) ∨ (p = q ∧ j = l) := by
  obtain ⟨a,c,h⟩ := realizeThree (probe p q) (fun s => subProbe s p q)
  refine ⟨a,c,fun i j k l => ?_⟩
  have sw := h.swap (fun _ _ _ => Orbit.reverse ..)
  rw [Laws,and_iff_left sw,changeSides (left h i j) (right h k l),
    Orbit.ground (apart p q p) (apart p q l),hitIff,hitIff,hitIff,hitIff]
  omega

end Shift
end FrontierResearch.Simple81
