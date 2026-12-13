import FrontierResearch.Gate

/-! The Scott codes have a final sender. The constructor arguments
are closed subcodes. No reduction of a handler is required. -/
namespace FrontierResearch.Realizers
open T Budget Plotkin
local infixl:72 " ⬝ " => T.ap

def num : Nat → T
  | 0 => wrap 3 (v 0 ⬝ v 2)
  | n+1 => wrap 3 (v 0 ⬝ (v 1 ⬝ num n ⬝ ident))

def tree : T → T
  | v i => wrap 4 (v 0 ⬝ (v 3 ⬝ num i ⬝ ident))
  | ap f a => wrap 4 (v 0 ⬝ (v 2 ⬝ tree f ⬝ ident ⬝ tree a ⬝ ident))
  | lam b => wrap 4 (v 0 ⬝ (v 1 ⬝ tree b ⬝ ident))

theorem numClosed (n) : Closed (num n) := by
  induction n with
  | zero => simp [num,Closed]
  | succ _ ih => simp [num,Closed,ident,bigger ih]

theorem numNormal (n) : Normal (num n) := by
  induction n <;> simp [num,Head,ident, *]

theorem numInj {i j} (e : num i = num j) : i = j := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [num]
  | succ i h =>
    cases j with
    | zero => simp [num] at e
    | succ j =>
      simp only [num,wrap,lam.injEq,ap.injEq,true_and,and_true] at e
      exact congrArg Nat.succ (h e)

theorem treeClosed (t) : Closed (tree t) := by
  induction t with
  | v i => simp [tree,Closed,ident,bigger (numClosed i)]
  | ap _ _ h j => simp [tree,Closed,ident,bigger h,bigger j]
  | lam _ h => simp [tree,Closed,ident,bigger h]

theorem treeNormal (t) : Normal (tree t) := by
  induction t <;> simp [tree,Head,ident,numNormal, *]

theorem treeInj {p q} (e : tree p = tree q) : p = q := by
  induction p generalizing q with
  | v i =>
    cases q <;> simp [tree] at e
    exact congrArg v (numInj e)
  | lam _ h =>
    cases q <;> simp [tree] at e
    exact congrArg lam (h e)
  | ap _ _ h j =>
    cases q <;> simp [tree] at e
    rw [h e.1,j e.2]

theorem zeroCase (z s) : Path 0 (num 0 ⬝ z ⬝ s ⬝ ident) z := by
  have h := deliver 2 (v 2) v (push ident (push s (one z)))
  rw [subId] at h
  exact joinFree h (identity _)

theorem succCase (n z s) : Path 0 (num (n+1) ⬝ z ⬝ s ⬝ ident) (s ⬝ num n ⬝ ident) := by
  have h := deliver 2 (v 1 ⬝ num n ⬝ ident) v (push ident (push s (one z)))
  rw [subId] at h
  simp only [sub,fixed (numClosed n)] at h
  exact joinFree h (identity _)

def args (g f h : T) := push ident (push h (push f (one g)))

theorem varCase (i g f h) :
    Path 0 (tree (v i) ⬝ g ⬝ f ⬝ h ⬝ ident) (g ⬝ num i ⬝ ident) := by
  have j := deliver 3 (v 3 ⬝ num i ⬝ ident) v (args g f h)
  rw [subId] at j
  simp only [sub,fixed (numClosed i)] at j
  exact joinFree j (identity _)

theorem appCase (p q g f h) :
    Path 0 (tree (p ⬝ q) ⬝ g ⬝ f ⬝ h ⬝ ident) (f ⬝ tree p ⬝ ident ⬝ tree q ⬝ ident) := by
  have j := deliver 3 (v 2 ⬝ tree p ⬝ ident ⬝ tree q ⬝ ident) v (args g f h)
  rw [subId] at j
  simp only [sub,fixed (treeClosed p),fixed (treeClosed q)] at j
  exact joinFree j (identity _)

theorem lamCase (p g f h) :
    Path 0 (tree (lam p) ⬝ g ⬝ f ⬝ h ⬝ ident) (h ⬝ tree p ⬝ ident) := by
  have j := deliver 3 (v 1 ⬝ tree p ⬝ ident) v (args g f h)
  rw [subId] at j
  simp only [sub,fixed (treeClosed p)] at j
  exact joinFree j (identity _)

end FrontierResearch.Realizers
