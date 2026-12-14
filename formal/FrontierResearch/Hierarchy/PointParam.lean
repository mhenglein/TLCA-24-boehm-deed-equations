import FrontierResearch.Hierarchy.PointKernel

/-! A single fixed gate. The two stream programs travel as arguments
of every command. They can be open and reduce independently. -/
namespace FrontierResearch.Hierarchy.Enumerable
open T Budget Trace Diagram Observe Realizers
local infixl:72 " ⬝ " => T.ap

def sample (l : T) (i : Nat) := l ⬝ num i
def cmd (p : T) (j : Nat) (i l r x z : T) :=
  p ⬝ markers 4 j ⬝ i ⬝ l ⬝ r ⬝ x ⬝ z ⬝ ident
def f (d i l r x z : T) := cmd (d ⬝ d) 1 i l r x z
def g (d i l r : T) := cmd (d ⬝ d) 2 i l r ident ident
def h (d i l r x : T) := f d i l r x (g d i l r)

def branch (d j i l r x z : T) :=
  Program.pick j ident
    (Commands.pair (h d (Program.advance i) l r (r ⬝ i)) (g d i l r))
    (f d i l r (l ⬝ i) (Commands.pair (h d (Program.advance i) l r x) z))

def source := wrap 7 (v 0 ⬝ branch (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1))
def ask (j i : Nat) := cmd (start source) j (num i)
def answer (j i : Nat) := cmd (result source) j (num i)
def F (i : Nat) := ask 1 i
def G (i l r) := ask 2 i l r ident ident
def H (i l r x) := F i l r x (G i l r)
def nextF (i l r x z) := F i l r (sample l i) (Commands.pair (H (i+1) l r x) z)
def nextG (i l r) := Commands.pair (H (i+1) l r (sample r i)) (G i l r)

theorem subCmd (σ p j i l r x z) (hj : j < 4) :
    sub σ (cmd p j i l r x z) =
      cmd (sub σ p) j (sub σ i) (sub σ l) (sub σ r) (sub σ x) (sub σ z) := by
  simp only [cmd,sub,fixed (selectorClosed hj)]
  rfl

theorem subH (σ i l r x) :
    sub σ (H i l r x) = H i (sub σ l) (sub σ r) (sub σ x) := by
  have shut : Closed (start source) := ⟨(gateData _).1,(gateData _).1⟩
  simp only [H,G,F,ask,subCmd _ _ 1 _ _ _ _ _ (by decide),subCmd _ _ 2 _ _ _ _ _ (by decide),
    fixed shut,fixed (numClosed _)]
  rfl

theorem subBranch (σ d j i l r x z) :
    sub σ (branch d j i l r x z) = branch (sub σ d) (sub σ j) (sub σ i)
      (sub σ l) (sub σ r) (sub σ x) (sub σ z) := by
  have subPair (p q) : sub σ (Commands.pair p q) =
      Commands.pair (sub σ p) (sub σ q) := rfl
  simp only [branch,Program.pick,h,f,g,subPair,subCmd _ _ 1 _ _ _ _ _ (by decide),
    subCmd _ _ 2 _ _ _ _ _ (by decide),sub,Program.advanceSub]
  rfl

theorem dispatch (j i l r x z) :
    Path 0 (answer j i l r x z)
      (branch (Budget.gate source) (markers 4 j) (num i) l r x z) := by
  let env := push ident (push z (push x (push r (push l (push (num i) (one (markers 4 j)))))))
  have k := deliver 6 (branch (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1))
    (Program.selfEnv source) env
  rw [sub,subBranch] at k
  exact joinFree k (Budget.identity _)

theorem advanceF (i l r x z) : Path 0 (answer 1 i l r x z) (nextF i l r x z) := by
  apply joinFree (dispatch ..)
  dsimp only [branch]
  rw [Program.advanceEq]
  exact Program.select 1 _ _ _ (by decide)

theorem advanceG (i l r) : Path 0 (answer 2 i l r ident ident) (nextG i l r) := by
  apply joinFree (dispatch ..)
  dsimp only [branch]
  rw [Program.advanceEq]
  exact Program.select 2 _ _ _ (by decide)

theorem startCmd (j i l r x z) : ask j i l r x z ≈β answer j i l r x z :=
  (((((((release source).app _).app _).app _).app _).app _).app _).app _ |>.conv

theorem expand (i l r x) : H i l r x ≈β nextF i l r x (G i l r) :=
  (startCmd ..).trans (advanceF ..).conv

theorem ascend {i l r x y} (e : H (i+1) l r x ≈β H (i+1) l r y) :
    H i l r x ≈β H i l r y := by
  apply (expand ..).trans
  apply Conv.trans _ (expand ..).symm
  exact ((Conv.refl _).app (((Conv.refl _).app e).app (.refl _))).app (.refl _)

theorem identify (l r i) : H 0 l r (sample l i) ≈β H 0 l r (sample r i) := by
  have e : G i l r ≈β nextG i l r := (startCmd ..).trans (advanceG ..).conv
  have same : H i l r (sample l i) ≈β H i l r (sample r i) :=
    (((Conv.refl _).app e).app (.refl _)).trans (expand ..).symm
  suffices ∀ k x y, H k l r x ≈β H k l r y → H 0 l r x ≈β H 0 l r y from this _ _ _ same
  intro k x y p
  induction k with
  | zero => exact p
  | succ _ ih => exact ih (ascend p)

end FrontierResearch.Hierarchy.Enumerable
