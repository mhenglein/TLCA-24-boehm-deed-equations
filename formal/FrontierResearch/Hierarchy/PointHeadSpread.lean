import FrontierResearch.Hierarchy.PointShortHead

/-! Lifting a reduction out of an inserted expansion. A beta
contraction consuming a new binder is idle at its old root. -/
namespace FrontierResearch.Hierarchy.Saturation
open T Trace
local infixl:72 " ⬝ " => T.ap

variable {d n m k i : Nat} {p q a b r s : T}

theorem AtHead.body (g : AtHead n k p) (j : Par (wk p ⬝ v 0) r) :
    ∃ u, Par p u ∧ r = wk u ⬝ v 0 := by
  generalize e : wk p = t at j
  cases j with
  | app a b =>
    cases b
    rw [← e] at a
    obtain ⟨t,x,rfl⟩ := unren a
    exact ⟨t,x,rfl⟩
  | beta => exact ((g.rename Nat.succ).neutral _ e).elim

theorem Insert.functionStep (g : Insert d n p (lam q)) (j : Par p r)
    (t : Insert d n r (lam s)) (h : Par a b) {c} (u : Insert d n b c) :
    ∃ w, Par (p ⬝ a) w ∧ Insert d n w (sub (one c) s) := by
  cases g with
  | abs =>
    cases j with
    | abs j =>
      cases t with
      | abs t => exact ⟨_,.beta j h,t.beta u⟩
      | pad e => exact (e.neutral _ rfl).elim
  | pad e =>
    cases t with
    | abs => exact ((e.step j).neutral _ rfl).elim
    | pad _ _ v' =>
      have z := v'.beta u
      rw [sub,dropWk,sub,one] at z
      exact ⟨_,.app j h,z⟩

theorem Insert.step (h : Insert d n p q) (j : Par q r) :
    ∃ s, Par p s ∧ Insert d n s r := by
  induction h generalizing r with
  | name => cases j; exact ⟨_,.var _,.name _⟩
  | app g _ l u =>
    cases j with
    | app a b =>
      obtain ⟨_,x,y⟩ := l a
      obtain ⟨_,i,k⟩ := u b
      exact ⟨_,.app x i,.app y k⟩
    | beta a b =>
      obtain ⟨_,x,y⟩ := l (.abs a)
      obtain ⟨_,i,k⟩ := u b
      exact g.functionStep x y i k
  | abs _ ih =>
    cases j with
    | abs j =>
      obtain ⟨_,a,b⟩ := ih j
      exact ⟨_,.abs a,.abs b⟩
  | pad g w _ ih =>
    cases j with
    | abs j =>
      obtain ⟨_,a,b⟩ := ih j
      obtain ⟨_,u,rfl⟩ := g.body a
      exact ⟨_,u,.pad (g.step u) w b⟩

theorem Insert.run (h : Insert d n p q) (j : Run i q r) :
    ∃ s, Run i p s ∧ Insert d n s r := by
  induction j generalizing p with
  | nil => exact ⟨_,.nil,h⟩
  | step j _ ih =>
    obtain ⟨_,a,b⟩ := h.step j
    obtain ⟨_,x,y⟩ := ih b
    exact ⟨_,.step a x,y⟩

def wide : Nat → T → T
  | 0, p => p
  | d+1, p => lam (wide d (wk p ⬝ v 0))

theorem Insert.headPad (e : AtHead n k p) (g : k + i ≤ d) : Insert d n p (wide i p) := by
  induction i generalizing n k p with
  | zero => exact .same _ _ _
  | succ i ih =>
    exact .pad e (by omega) (ih ((e.rename Nat.succ).next _) (by omega))

def widen (d n : Nat) : Env := Interpolate.put n (wide d (v n))

theorem Insert.all (d n p) : Insert d n p (sub (widen d n) p) := by
  have g : Insert d n (sub v p) (sub (widen d n) p) := by
    apply (Insert.same p d n).subst rfl
    intro i
    by_cases a : i = n
    · subst i
      simp only [widen,Interpolate.put]
      exact Insert.headPad .start (by omega)
    · simp only [widen,Interpolate.put,if_neg a]; exact .name _
  rwa [subId] at g

end FrontierResearch.Hierarchy.Saturation
