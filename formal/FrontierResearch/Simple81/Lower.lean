import FrontierResearch.Simple81.Mask

/-! Side-by-side evaluation at the two lower orders and agreement
at all higher orders. All equations use the same closed row. -/
namespace FrontierResearch.Simple81
open T Trace Rows Plotkin Hierarchy.Merge
local infixl:72 " ⬝ " => T.ap

def atRow (s : Env) (n i j k l : Nat) :=
  sub s (side n false i j) ≈β sub s (side n true k l)

def install (n : Nat) (a b : T) : Env := fun j => if j = n+1 then a else b

theorem installClosed {a b} (ca : Closed a) (cb : Closed b) (n i) :
    Closed (install n a b i) := by
  unfold install
  split <;> assumption

theorem installSide {a b} (ca : Closed a) (cb : Closed b) (n right i j) :
    sub (install n a b) (side n right i j) =
      b ⬝ lam (test right i j a b) ⬝ wrap 3 (swapTest right a) := by
  rw [subSide (installClosed ca cb ..)]
  simp [install,wk,fixedRen cb]

theorem rigidTarget (n p q) : ∃ a, Closed a ∧
    ∀ i j k l, atRow (install n a loop) n i j k l ↔
      (j = p ∧ l = q) ∨ (p = q ∧ j = l) := by
  obtain ⟨a,ca,h⟩ := Shift.target p q
  refine ⟨a,ca,fun i j k l => ?_⟩
  rw [atRow,installSide ca Shift.loopClosed,installSide ca Shift.loopClosed,
    cancelTwo rigidLoop]
  exact h ..

namespace Mask

def checked (f : T) (right : Bool) (i j : Nat) :=
  if right then f ⬝ field i ⬝ loop ⬝ (loop ⬝ field j)
  else f ⬝ loop ⬝ field i ⬝ (loop ⬝ field j)

theorem evaluate {f} (cf : Closed f) (n right i j) :
    sub (install n f pivot) (side n right i j) ≈β
      loop ⬝ checked f right i j ⬝ wrap 3 (swapTest right f) := by
  rw [installSide cf shut]
  apply Conv.app _ (.refl _)
  refine (beta ..).trans ((Conv.refl _).app ?_)
  apply Conv.trans (beta ..)
  cases right <;> simp only [test,checked,field,Bool.false_eq_true,if_true,if_false,
    sub,fixed cf,subExpand,fixed shut] <;> exact .refl _

theorem cancelTest {a b p q} :
    loop ⬝ a ⬝ wrap 3 p ≈β loop ⬝ b ⬝ wrap 3 q ↔ a ≈β b ∧ p ≈β q := by
  constructor
  · intro e
    obtain ⟨j,k⟩ := cancel (rigidApp rigidLoop _) (rigidApp rigidLoop _) e
    exact ⟨(cancel rigidLoop rigidLoop j).2,(wrap_iff 3 p q).mp k⟩
  · rintro ⟨e,j⟩
    exact ((Conv.refl _).app e).app ((wrap_iff 3 p q).mpr j)

theorem target (n a b c d) : ∃ f, Closed f ∧ ∀ i j k l,
    atRow (install n f pivot) n i j k l ↔
      (digit i = digit a ∧ digit j = digit b) ∧ (digit k = digit c ∧ digit l = digit d) := by
  obtain ⟨f,cf,g⟩ := realizeThree _ (subProbe a b c d)
  have sw := g.swap (fun _ _ _ =>
    congrData _ _ (pairCongr (.refl _) (Orbit.twoSwap ..)))
  refine ⟨f,cf,fun i j k l => ?_⟩
  rw [atRow,changeSides (evaluate cf ..) (evaluate cf ..),cancelTest,and_iff_left sw]
  exact (changeSides (g ..) (g ..)).trans (matchesIff ..)

end Mask

theorem absorb {b p d i} (h : b ≈β wrap d p) (u : i ≤ d) : expand i b ≈β b := by
  induction i generalizing b d with
  | zero => exact .refl _
  | succ i ih =>
    cases d with
    | zero => omega
    | succ d =>
      have c : wk b ⬝ v 0 ≈β wrap d p :=
        (((h.map wk (fun j => j.rename _)).app (.refl _))).trans (openLambda _)
      exact ((ih c (by omega)).trans c).abs.trans h.symm

theorem sameTest {i j k l b}
    (h : expand i b ≈β expand k b) (g : expand j b ≈β expand l b) (a r) :
    test r i j a b ≈β test r k l a b := by
  cases r with
  | false => exact ((Conv.refl _).app h).app ((Conv.refl _).app g)
  | true => exact (((Conv.refl _).app h).app (.refl _)).app ((Conv.refl _).app g)

theorem rowCongr {s : Env} {n i j k l i' j' k' l'}
    (a : Closed (s (n+1))) (b : Closed (s 0))
    (p : expand i (s 0) ≈β expand i' (s 0)) (q : expand j (s 0) ≈β expand j' (s 0))
    (r : expand k (s 0) ≈β expand k' (s 0)) (t : expand l (s 0) ≈β expand l' (s 0)) :
    atRow s n i j k l ↔ atRow s n i' j' k' l' := by
  simp only [atRow,subSide a,wk,fixedRen b]
  exact changeSides (((Conv.refl _).app (sameTest p q ..).abs).app (.refl _))
    (((Conv.refl _).app (sameTest r t ..).abs).app (.refl _))

theorem zeroOne {b p i j} (h : b ≈β lam p) (e : Mask.digit i = Mask.digit j) :
    expand i b ≈β expand j b := by
  by_cases x : i = j
  · rw [x]; exact .refl _
  unfold Mask.digit at e
  have c : b ≈β wrap 1 p := h
  exact (absorb c (i:=i) (by omega)).trans (absorb c (by omega)).symm

/-- The order-one formula is sufficient on every row exposing a lambda. -/
theorem oneAgree {s : Env} {n i j k l i' j' k' l' p}
    (a : Closed (s (n+1))) (b : Closed (s 0)) (h : s 0 ≈β lam p)
    (e : (Mask.digit i = Mask.digit i' ∧ Mask.digit j = Mask.digit j') ∧
      (Mask.digit k = Mask.digit k' ∧ Mask.digit l = Mask.digit l')) :
    atRow s n i j k l ↔ atRow s n i' j' k' l' :=
  rowCongr a b (zeroOne h e.1.1) (zeroOne h e.1.2) (zeroOne h e.2.1) (zeroOne h e.2.2)

/-- All four sites agree when the last reading exposes enough binders. -/
theorem highAgree {s : Env} {n i j k l d p}
    (a : Closed (s (n+1))) (b : Closed (s 0)) (h : s 0 ≈β wrap d p)
    (hi : i ≤ d) (hj : j ≤ d) (hk : k ≤ d) (hl : l ≤ d) :
    atRow s n i j k l ↔ atRow s n 0 0 0 0 :=
  rowCongr a b (absorb h hi) (absorb h hj) (absorb h hk) (absorb h hl)

end FrontierResearch.Simple81
