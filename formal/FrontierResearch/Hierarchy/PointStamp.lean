import FrontierResearch.Hierarchy.PointFrozen

/-! Replace every distinguished variable (full = true) or an
arbitrary selection of its occurrences (full = false) by independent
reducts of t. -/
namespace FrontierResearch.Hierarchy.Permanent
open T Rows Plotkin Trace Layer Interpolate
local infixl:72 " ⬝ " => T.ap

inductive Stamp (t : T) (full : Bool) : Nat → T → T → Prop where
  | name {i n} : (full = true → i ≠ n) → Stamp t full n (v i) (v i)
  | fill {n i u} : Run i t u → Stamp t full n (v n) u
  | app {n f g a b} : Stamp t full n f g → Stamp t full n a b →
      Stamp t full n (f ⬝ a) (g ⬝ b)
  | abs {n p q} : Stamp t full (n+1) p q → Stamp t full n (lam p) (lam q)

variable {n m i : Nat} {p q r s t : T} {full : Bool}

theorem Stamp.upOne (h : Stamp t full n p q) (c : Closed t)
    {f} (a : Higher n m f) (b : ∀ i, i < n → f i < m) :
    Stamp t full m (ren f p) (ren f q) := by
  induction h generalizing m f with
  | @name i n e =>
    apply Stamp.name
    intro j
    by_cases l : i < n
    · exact Nat.ne_of_lt (b i l)
    obtain ⟨k,rfl⟩ : ∃ k, i = k+n := ⟨i-n,by omega⟩
    rw [a k]
    have := e j
    omega
  | fill e => rw [ren,a.atMark,fixedRen (runScope c e)]; exact .fill e
  | app _ _ l r => exact .app (l a b) (r a b)
  | abs _ ih =>
    apply Stamp.abs
    apply ih a.more
    intro i j
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (b i (Nat.lt_of_succ_lt_succ j))

theorem Stamp.subst (h : Stamp t full n p q) (c : Closed t)
    {σ τ} (a : Above n m σ) (b : Above n m τ)
    (g : ∀ i, i < n → Stamp t full m (σ i) (τ i)) :
    Stamp t full m (sub σ p) (sub τ q) := by
  induction h generalizing m σ τ with
  | @name i n e =>
    by_cases l : i < n
    · exact g i l
    obtain ⟨k,rfl⟩ : ∃ k, i = k+n := ⟨i-n,by omega⟩
    rw [sub,sub,a k,b k]
    exact .name (by intro j; have := e j; omega)
  | fill e => rw [sub,a.atMark,fixed (runScope c e)]; exact .fill e
  | app _ _ l r => exact .app (l a b g) (r a b g)
  | abs _ ih =>
    apply Stamp.abs
    apply ih a.more b.more
    intro i j
    cases i with
    | zero => exact .name (by omega)
    | succ i =>
      exact (g i (Nat.lt_of_succ_lt_succ j)).upOne c (higherSucc _)
        (fun _ k => Nat.succ_lt_succ k)

theorem Stamp.beta (h : Stamp t full (n+1) p q) (j : Stamp t full n r s)
    (c : Closed t) : Stamp t full n (sub (one r) p) (sub (one s) q) := by
  apply h.subst c (aboveOne _ _) (aboveOne _ _)
  intro i l
  cases i with
  | zero => exact j
  | succ => exact .name (by omega)

theorem Stamp.step (h : Stamp t full n p q) (c : Closed t) (d : Rigid t) (j : Par q r) :
    ∃ s, Par p s ∧ Stamp t full n s r := by
  induction h generalizing r with
  | name e => cases j; exact ⟨_,.var _,.name e⟩
  | fill e => exact ⟨_,.var _,.fill (e.cat (.step j .nil))⟩
  | abs _ ih =>
    cases j with
    | abs j =>
      obtain ⟨_,g,k⟩ := ih j
      exact ⟨_,.abs g,.abs k⟩
  | app hx _ l r =>
    cases j with
    | app x y =>
      obtain ⟨_,f,g⟩ := l x
      obtain ⟨_,h,k⟩ := r y
      exact ⟨_,.app f h,.app g k⟩
    | beta x y =>
      obtain ⟨_,f,g⟩ := l (.abs x)
      obtain ⟨_,h,k⟩ := r y
      cases hx with
      | fill e => exact (d _ e.conv).elim
      | abs =>
        cases f with
        | abs f =>
          cases g with
          | abs g => exact ⟨_,.beta f h,g.beta k c⟩

theorem Stamp.run (h : Stamp t full n p q) (c : Closed t) (d : Rigid t) (j : Run i q r) :
    ∃ s, Run i p s ∧ Stamp t full n s r := by
  induction j generalizing p with
  | nil => exact ⟨_,.nil,h⟩
  | step a _ ih =>
    obtain ⟨_,f,g⟩ := h.step c d a
    obtain ⟨_,h,k⟩ := ih g
    exact ⟨_,.step f h,k⟩

theorem Stamp.all (c : Closed t) (p n) : Stamp t true n p (sub (put n t) p) := by
  induction p generalizing n with
  | v i =>
    by_cases j : i = n
    · subst i; rw [sub,put,if_pos rfl]; exact .fill .nil
    · rw [sub,put,if_neg j]; exact .name (fun _ => j)
  | lam p ih => rw [sub,extend c]; exact .abs (ih _)
  | ap _ _ l r => exact .app (l _) (r _)

theorem Frozen.still (c : Frozen t) (j : Run i t q) : q = t := by
  induction i generalizing q with
  | zero => cases j; rfl
  | succ _ ih =>
    cases j with
    | step a b => rw [c.step a] at b; exact ih b

theorem Stamp.value (h : Stamp t true n p q) (c : Frozen t) : sub (put n t) p = q := by
  induction h with
  | name j => rw [sub,put,if_neg (j rfl)]
  | fill e => rw [sub,put,if_pos rfl,c.still e]
  | abs _ ih => rw [sub,extend c.closed,ih]
  | app _ _ l r => rw [sub,l,r]

theorem Frozen.lift (c : Frozen t) (j : Run i (sub (put n t) p) r) :
    ∃ s, Run i p s ∧ sub (put n t) s = r := by
  obtain ⟨_,g,h⟩ := (Stamp.all c.closed p n).run c.closed c.rigid j
  exact ⟨_,g,h.value c⟩

theorem Stamp.clear (h : Stamp t full n p q) (c : Frozen t) (a : ¬ Has t q) : p = q := by
  induction h with
  | name => rfl
  | fill e => rw [c.still e] at a; exact (a .here).elim
  | app _ _ l r => rw [l (fun j => a (.left j)),r (fun j => a (.right j))]
  | abs _ ih => rw [ih (fun j => a (.under j))]

theorem Stamp.same (p n t) : Stamp t false n p p := by
  induction p generalizing n with
  | v => exact .name (by simp)
  | lam _ ih => exact .abs (ih _)
  | ap _ _ l r => exact .app (l _) (r _)

theorem Stamp.orient (c : Closed t) (a : ¬ Has t p)
    (j : sub (put n t) p = sub (put n t) q) : Stamp t false n p q := by
  induction p generalizing n q with
  | v i =>
    by_cases e : i = n
    · subst i
      rw [sub,put,if_pos rfl] at j
      rcases origin c j.symm with rfl | rfl
      · exact Stamp.same ..
      · exact .fill .nil
    rw [sub,put,if_neg e] at j
    cases q with
    | v k =>
      rw [sub,put] at j
      split at j
      · cases j; exact (a .here).elim
      · cases j; exact Stamp.same ..
    | lam | ap => contradiction
  | lam p ih =>
    cases q with
    | v k =>
      rw [sub,put] at j
      split at j
      · rcases origin c j with e | e
        · contradiction
        · exact (a (e ▸ .here)).elim
      · contradiction
    | lam q =>
      simp only [sub,extend c,lam.injEq] at j
      exact .abs (ih (fun h => a (.under h)) j)
    | ap => contradiction
  | ap x y l r =>
    cases q with
    | v k =>
      simp only [sub,put] at j
      split at j
      · rcases origin (n:=n) (p:=x ⬝ y) c j with e | e
        · contradiction
        · exact (a (e ▸ .here)).elim
      · contradiction
    | lam => contradiction
    | ap f g =>
      simp only [sub,ap.injEq] at j
      exact .app (l (fun h => a (.left h)) j.1) (r (fun h => a (.right h)) j.2)

end FrontierResearch.Hierarchy.Permanent
