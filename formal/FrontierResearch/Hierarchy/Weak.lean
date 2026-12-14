import FrontierResearch.Certificate.Simulate
import FrontierResearch.Recovery

/-! The same indexed rounds also pull back a weak-head computation.
It stops at a lambda with no pending argument. -/
namespace FrontierResearch.Hierarchy
open T HeadEval

inductive Halts : T → List T → Nat → Prop where
  | done : Halts (lam p) [] 0
  | push : Halts p (a :: xs) n → Halts (ap p a) xs (n+1)
  | pop : Halts (sub (one a) p) xs n → Halts (lam p) (a :: xs) (n+1)

theorem backward {p q n xs ys m} (f : Weight p q n) (a : Args xs ys) (e : Halts q ys m) :
    ∃ d, Halts p xs d := by
  induction m using Nat.strongRecOn generalizing p q n xs ys with
  | ind _ outer =>
    induction n using Nat.strongRecOn generalizing p q xs ys with
    | ind _ inner =>
      cases f with
      | var => cases e
      | app h u =>
        cases e with
        | push g =>
          obtain ⟨_,j⟩ := outer _ (Nat.lt_succ_self _) h (.cons u a) g
          exact ⟨_,.push j⟩
      | abs h =>
        cases e with
        | done => cases a; exact ⟨_,.done⟩
        | pop g =>
          cases a with
          | cons u r =>
            obtain ⟨_,j⟩ := outer _ (Nat.lt_succ_self _) (HeadEval.single h u) r g
            exact ⟨_,.pop j⟩
      | beta h u =>
        obtain ⟨_,j⟩ := inner _ (by omega) (HeadEval.single h u) a e
        exact ⟨_,.push (.pop j)⟩

theorem reachesLam {p q} (h : p ≈β lam q) : ∃ n, Halts p [] n := by
  obtain ⟨k,_,_,l,r⟩ := h
  obtain ⟨t,rfl,_⟩ := peelLam r
  clear r
  induction k generalizing p with
  | zero => cases l; exact ⟨_,.done⟩
  | succ _ ih =>
    cases l with
    | step j g =>
      obtain ⟨_,u⟩ := Weight.ofPar j
      obtain ⟨_,e⟩ := ih g
      exact backward u .nil e

/-- Every finite head computation to the fresh variable survives
substitution. A specialization that halts must halt on its chosen branch. -/
theorem branch {p xs d} (e : Eval p xs d) (s : Env) {n}
    (h : Halts (sub s p) (xs.map (sub s)) n) : ∃ k, k ≤ n ∧ Halts (s 0) [] k := by
  induction e generalizing n with
  | done => exact ⟨n,Nat.le_refl _,h⟩
  | push _ ih =>
    rw [sub] at h
    cases h with
    | push g =>
      obtain ⟨_,a,b⟩ := ih g
      exact ⟨_,Nat.le_succ_of_le a,b⟩
  | pop _ ih =>
    rw [sub,List.map_cons] at h
    cases h with
    | pop g =>
      rw [betaSub] at g
      obtain ⟨_,a,b⟩ := ih g
      exact ⟨_,Nat.le_succ_of_le a,b⟩

end FrontierResearch.Hierarchy
