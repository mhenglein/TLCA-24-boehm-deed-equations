import FrontierResearch.Hierarchy.PointShift

/-! At depth n, replace w (slot n) by z I T using z in slot n+1.
A join after this substitution can be lifted, allowing different
copies of T in the image to progress by different amounts. -/
namespace FrontierResearch.Hierarchy.Interpolate
open T Rows Trace Plotkin Layer
local infixl:72 " ⬝ " => T.ap

def plug (n : Nat) (t) := v (n+1) ⬝ ident ⬝ over (n+2) t
def put (n : Nat) (t : T) : Env := fun i => if i = n then t else v i
def env (n t) := put n (plug n t)

inductive Image (t : T) : Nat → T → T → Prop where
  | name {n i} : i ≠ n → Image t n (v i) (v i)
  | abs {n p q} : Image t (n+1) p q → Image t n (lam p) (lam q)
  | app {n p q r s} : Image t n p q → Image t n r s → Image t n (p ⬝ r) (q ⬝ s)
  | hole {n u} : t ≈β u → Image t n (v n) (plug n u)

variable {n m i : Nat} {p q r s t u : T}

theorem Image.rename (h : Image t n p q) {f : Nat → Nat}
    (mark : Higher n m f) (a : ∀ i, i < n → f i < m) : Image t m (ren f p) (ren f q) := by
  induction h generalizing m f with
  | @name n i ne =>
    apply Image.name
    by_cases l : i < n
    · exact Nat.ne_of_lt (a i l)
    obtain ⟨j,rfl⟩ : ∃ j, i = j+n := ⟨i-n,by omega⟩
    rw [mark j]
    omega
  | abs _ ih =>
    apply Image.abs
    apply ih (f:=up f) mark.more
    intro i j
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (a i (Nat.lt_of_succ_lt_succ j))
  | app _ _ l r => exact .app (l mark a) (r mark a)
  | hole e =>
    simp only [plug,ren,mark.atMark,mark.next.atMark,renOver mark.next.next,
      fixedRen (show Closed ident by simp [Closed,ident])]
    exact .hole e

theorem Image.subst (h : Image t n p q) {σ τ : Env}
    (left : Above n m σ) (right : Above n m τ)
    (a : ∀ i, i < n → Image t m (σ i) (τ i)) : Image t m (sub σ p) (sub τ q) := by
  induction h generalizing m σ τ with
  | @name n i ne =>
    by_cases l : i < n
    · exact a i l
    obtain ⟨j,rfl⟩ : ∃ j, i = j+n := ⟨i-n,by omega⟩
    rw [sub,sub,left j,right j]
    exact .name (by omega)
  | abs _ ih =>
    apply Image.abs
    apply ih (σ:=ext σ) (τ:=ext τ) left.more right.more
    intro i j
    cases i with
    | zero => exact .name (by omega)
    | succ i =>
      exact (a i (Nat.lt_of_succ_lt_succ j)).rename (higherSucc _) (fun _ h => Nat.succ_lt_succ h)
  | app _ _ l r => exact .app (l left right a) (r left right a)
  | hole e =>
    simp only [plug,sub,left.atMark,right.next.atMark,subOver right.next.next,
      fixed (show Closed ident by simp [Closed,ident])]
    exact .hole e

theorem Image.beta (b : Image t (n+1) p q) (j : Image t n r s) :
    Image t n (sub (one r) p) (sub (one s) q) := by
  apply b.subst (aboveOne n r) (aboveOne n s)
  intro i l
  cases i with
  | zero => exact j
  | succ i => exact .name (by omega)

theorem Image.step (h : Image t n p q) (j : Par q r) : ∃ s, Par p s ∧ Image t n s r := by
  induction h generalizing r with
  | name a => cases j; exact ⟨_,.var _,.name a⟩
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
      cases hx
      cases g with
      | abs g =>
        cases f with
        | abs f => exact ⟨_,.beta f h,g.beta k⟩
  | hole e =>
    cases j with
    | app x y =>
      cases x with
      | app a b =>
        cases a
        obtain ⟨_,r,rfl⟩ := unren y
        rw [still (p:=ident) trivial b]
        exact ⟨_,.var _,.hole (e.trans r.conv)⟩

theorem Image.run (h : Image t n p q) (j : Run i q r) : ∃ s, Run i p s ∧ Image t n s r := by
  induction j generalizing p with
  | nil => exact ⟨_,.nil,h⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.step a
    obtain ⟨_,w,z⟩ := ih v
    exact ⟨_,.step u w,z⟩

theorem putExt (n t) : ext (put n t) = put (n+1) (wk t) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    by_cases e : i = n <;> simp [ext,put,e]

theorem envExt (n t) : ext (env n t) = env (n+1) t := by
  rw [env,putExt,env]
  simp only [plug,wk,ren,overSucc,fixedRen (show Closed ident by simp [Closed,ident])]

theorem start (n t p) : Image t n p (sub (env n t) p) := by
  induction p generalizing n with
  | v i =>
    by_cases e : i = n
    · subst i; rw [sub,env,put,if_pos rfl]; exact .hole (.refl _)
    · rw [sub,env,put,if_neg e]; exact .name e
  | lam p ih =>
    rw [sub,envExt]
    exact .abs (ih _)
  | ap f a l r => exact .app (l _) (r _)

def Avoid (n : Nat) : T → Prop
  | v i => i ≠ n
  | lam a => Avoid (n+1) a
  | ap a b => Avoid n a ∧ Avoid n b

theorem avoidRen (r : Nat → Nat) (h : ∀ i, r i ≠ n) (p) : Avoid n (ren r p) := by
  induction p generalizing n r with
  | v i => exact h i
  | ap _ _ a b => exact ⟨a _ h,b _ h⟩
  | lam p ih =>
    apply ih (up r)
    intro i
    cases i with
    | zero => exact Nat.zero_ne_add_one _
    | succ i => exact Nat.succ_ne_succ_iff.mpr (h i)

theorem Image.same (h : Image t n p q) (a : Avoid (n+1) q) : p = q := by
  induction h with
  | name => rfl
  | app _ _ l r => rw [l a.1,r a.2]
  | abs _ ih => exact congrArg lam (ih a)
  | hole => exact (a.1.1 rfl).elim

theorem Image.atPlug (h : Image t n p (plug n u)) :
    p = v n ∨ p = plug n u := by
  generalize e : plug n u = z at h
  cases h with
  | name | abs => contradiction
  | hole => exact .inl rfl
  | app f a =>
    cases e
    rw [a.same (avoidRen (fun i => i+(n+2)) (by intro; omega) u)]
    cases f with
    | app x y =>
      rw [y.same (by simp [ident,Avoid])]
      cases x
      exact .inr rfl

theorem parScope (h : Scope n p) (e : Par p q) : Scope n q := by
  induction e generalizing n with
  | var => exact h
  | abs _ ih => exact ih h
  | app _ _ l r => exact ⟨l h.1,r h.2⟩
  | beta _ _ l r =>
    apply scopeSub (l (n:=n+1) h.1)
    intro i j
    cases i with
    | zero => exact r h.2
    | succ i => exact Nat.lt_of_succ_lt_succ j

theorem runScope (h : Scope n p) (e : Run i p q) : Scope n q := by
  induction e with
  | nil => exact h
  | step j _ ih => exact ih (parScope h j)

end FrontierResearch.Hierarchy.Interpolate
