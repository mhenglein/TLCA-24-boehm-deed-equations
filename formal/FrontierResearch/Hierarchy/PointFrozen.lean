import FrontierResearch.Hierarchy.PointLift

/-! Literal closed subterms at arbitrary depths. A frozen term
cannot become a lambda or change in a parallel step. -/
namespace FrontierResearch.Hierarchy.Permanent
open T Rows Plotkin Trace Layer Interpolate
local infixl:72 " ⬝ " => T.ap

structure Frozen (t : T) : Prop where
  closed : Closed t
  head : Head t
  step : ∀ {u}, Par t u → u = t

inductive Has (t : T) : T → Prop where
  | here : Has t t
  | left {p q} : Has t p → Has t (p ⬝ q)
  | right {p q} : Has t q → Has t (p ⬝ q)
  | under {p} : Has t p → Has t (lam p)

variable {n i : Nat} {p q r t u : T}

theorem Has.trans (h : Has p q) (j : Has q r) : Has p r := by
  induction j with
  | here => exact h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | under _ ih => exact .under ih

theorem Has.inst (h : Has t p) (c : Closed t) (σ) : Has t (sub σ p) := by
  induction h generalizing σ with
  | here => rw [fixed c]; exact .here
  | left _ ih => exact .left (ih _)
  | right _ ih => exact .right (ih _)
  | under _ ih => exact .under (ih _)

theorem Has.height (h : Has t p) : ht t ≤ ht p := by
  induction h <;> first | omega | simp only [ht]; omega

theorem Has.normal (h : Has t p) (a : Normal p) : Normal t := by
  induction h with
  | here => exact a
  | left _ ih => exact ih a.2.1
  | right _ ih => exact ih a.2.2
  | under _ ih => exact ih a

theorem Frozen.rigid (h : Frozen t) : Rigid t := rigidOfStill h.head h.step

theorem Frozen.arg (h : Frozen t) (c : Closed u) (a : Normal u) : Frozen (t ⬝ u) := by
  refine ⟨⟨h.closed,c⟩,by simp [Head],?_⟩
  intro z e
  cases e with
  | beta => exact (h.head _ rfl).elim
  | app f g => rw [h.step f,still a g]

theorem frozenLoop : Frozen loop :=
  ⟨by simp [Closed,loop,delta],by simp [Head,loop],loopStill⟩

theorem unrelated (e : t ≠ u) (a : Normal u) : ¬ Has (loop ⬝ t) (loop ⬝ u) := by
  intro h
  cases h with
  | here => exact e rfl
  | left j =>
    have g := j.height
    simp only [ht] at g
    omega
  | right j => exact (j.normal a).2.1.1 _ rfl

theorem extend (c : Closed t) (n) : ext (put n t) = put (n+1) t := by
  rw [putExt,wk,fixedRen c]

theorem changed (c : Closed t) (n p) :
    sub (put n t) p = p ∨ Has t (sub (put n t) p) := by
  induction p generalizing n with
  | v i =>
    rw [sub,put]
    split
    · exact .inr .here
    · exact .inl rfl
  | lam p ih =>
    rw [sub,extend c]
    rcases ih (n+1) with e | e
    · exact .inl (congrArg lam e)
    · exact .inr (.under e)
  | ap f x l r =>
    rw [sub]
    rcases l n with e | e
    · rcases r n with h | h
      · exact .inl (by rw [e,h])
      · exact .inr (.right h)
    · exact .inr (.left e)

theorem origin (c : Closed t) (e : sub (put n t) p = t) : p = v n ∨ p = t := by
  cases p with
  | v i =>
    by_cases j : i = n
    · exact .inl (congrArg v j)
    · exact .inr (by simpa only [sub,put,if_neg j] using e)
  | lam p =>
    rw [sub,extend c] at e
    rcases changed c (n+1) p with h | h
    · rw [h] at e; exact .inr e
    · have g := h.height
      have j := congrArg ht e
      simp only [ht] at j
      omega
  | ap f x =>
    rw [sub] at e
    rcases changed c n f with g | g
    · rcases changed c n x with h | h
      · rw [g,h] at e; exact .inr e
      · have d := h.height
        have j := congrArg ht e
        simp only [ht] at j
        omega
    · have d := g.height
      have j := congrArg ht e
      simp only [ht] at j
      omega

theorem reflect (c : Closed u) (a : ¬ Has t u) (b : ¬ Has u t)
    (h : Has t (sub (put n u) p)) : Has t p := by
  induction p generalizing n with
  | v i =>
    rw [sub,put] at h
    split at h
    · exact (a h).elim
    · exact h
  | lam p ih =>
    rcases changed c n (lam p) with g | g
    · rwa [g] at h
    rw [sub,extend c] at h g
    cases h with
    | here => exact (b g).elim
    | under h => exact .under (ih h)
  | ap f x l r =>
    rcases changed c n (f ⬝ x) with g | g
    · rwa [g] at h
    rw [sub] at h g
    cases h with
    | here => exact (b g).elim
    | left h => exact .left (l h)
    | right h => exact .right (r h)

end FrontierResearch.Hierarchy.Permanent
