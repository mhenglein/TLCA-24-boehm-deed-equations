import FrontierResearch.Certificate.Head

/-! Pull a head calculation back through a parallel round. Stack entries
need only be related pairwise, with no bound on their costs. -/
namespace FrontierResearch.HeadEval
open T

inductive Args : List T → List T → Prop where
  | nil : Args [] []
  | cons : Weight a b j → Args xs ys → Args (a :: xs) (b :: ys)

theorem single {p q i a b j} (f : Weight p q i) (x : Weight a b j) :
    Weight (sub (one a) p) (sub (one b) q) (i + occ0 q * j) := by
  have g : ∀ t, Weight (one a t) (one b t) (pushCost j (fun _ => 0) t) := by
    intro t
    cases t with
    | zero => exact x
    | succ => exact .var _
  have r := f.inst g
  have z : pushCost 0 (fun _ => 0) = fun _ => 0 := by funext t; cases t <;> rfl
  rw [cost_insert,z,costZero,Nat.zero_add] at r
  exact r

theorem back {p q n xs ys m} (f : Weight p q n) (a : Args xs ys) (e : Eval q ys m) :
    ∃ d, Eval p xs d := by
  induction m using Nat.strongRecOn generalizing p q n xs ys with
  | ind m outer =>
    induction n using Nat.strongRecOn generalizing p q xs ys with
    | ind n inner =>
      cases f with
      | var =>
        cases e
        cases a
        exact ⟨_,.done⟩
      | app h u =>
        cases e with
        | push g =>
          obtain ⟨_,j⟩ := outer _ (Nat.lt_succ_self _) h (.cons u a) g
          exact ⟨_,.push j⟩
      | abs h =>
        cases e with
        | pop g =>
          cases a with
          | cons u r =>
            obtain ⟨_,j⟩ := outer _ (Nat.lt_succ_self _) (single h u) r g
            exact ⟨_,.pop j⟩
      | beta h u =>
        obtain ⟨_,j⟩ := inner _ (by omega) (single h u) a e
        exact ⟨_,.push (.pop j)⟩

theorem reach {p} (h : p ≈β v 0) : ∃ n, Eval p [] n := by
  obtain ⟨k,_,_,l,r⟩ := h
  have fixedVar {t k} (s : Run k (v 0) t) : t = v 0 := by
    induction k with
    | zero => cases s; rfl
    | succ _ ih => cases s with | step j g => cases j; exact ih g
  cases fixedVar r
  clear r
  induction k generalizing p with
  | zero => cases l; exact ⟨_,.done⟩
  | succ _ ih =>
    cases l with
    | step j g =>
      obtain ⟨_,u⟩ := Weight.ofPar j
      obtain ⟨_,e⟩ := ih g
      exact back u .nil e

end FrontierResearch.HeadEval
