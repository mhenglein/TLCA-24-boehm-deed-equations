import FrontierResearch.Hierarchy.PointShift

/-! Two uses of a fresh head. If h I and a differ, a free z can
encode two fresh names, a function in z r (r h r) and a datum in z I a.
The interpretation is stable under arbitrary parallel β-reductions. -/
namespace FrontierResearch.Hierarchy.Colour
open T Rows Trace Plotkin Layer
local infixl:72 " ⬝ " => T.ap

structure References where
  h : T
  a : T
  apart : ¬ h ⬝ ident ≈β a

/-- The original closed-reference case of the guard. -/
structure Data where
  h : T
  a : T
  ch : Closed h
  ca : Closed a
  apart : ¬ h ⬝ ident ≈β a

def Data.refs (d : Data) : References := ⟨d.h,d.a,d.apart⟩

/-- Depth n is the name of the marker, distinct from every ordinary
variable. Only the first argument of a function mark is interpreted. -/
inductive Read (d : References) : Nat → T → T → Prop where
  | name {n i} : i < n → Read d n (v i) (v i)
  | abs {n p q} : Read d (n+1) p q → Read d n (lam p) (lam q)
  | app {n p q r t} : Read d n p q → Read d n r t → Read d n (p ⬝ r) (q ⬝ t)
  | funMark {n r t s} : Read d n r t → s ≈β r ⬝ over (n+1) d.h ⬝ r →
      Read d n (v n ⬝ r ⬝ s) (v n ⬝ t)
  | argMark {n r s} : r ≈β ident → s ≈β over (n+1) d.a → Read d n (v n ⬝ r ⬝ s) (v (n+1))

variable {d : References} {n m i : Nat} {p q r s t u : T}

theorem Read.partialHead (j : Read d n (v n ⬝ r) q) : False := by
  cases j with
  | app h _ => cases h with | name h => omega

theorem different (e : s ≈β r ⬝ over (n+1) d.h ⬝ r) (i : r ≈β ident) (a : s ≈β over (n+1) d.a) : False := by
  have f := ((i.app (.refl (over (n+1) d.h))).trans (identity _)).app i
  have b := f.symm.trans (e.symm.trans a)
  apply d.apart
  apply overReflect (n:=n+1)
  have c : over (n+1) ident = ident := overClosed (by simp [Closed,ident]) _
  change over (n+1) d.h ⬝ over (n+1) ident ≈β _
  rwa [c]

theorem Read.unique (j : Read d n p q) (k : Read d n p t) : q = t := by
  induction j generalizing t with
  | name => cases k; rfl
  | abs _ ih => cases k with | abs k => rw [ih k]
  | app f _ l r =>
    cases k with
    | app x y => rw [l x,r y]
    | funMark | argMark => exact f.partialHead.elim
  | funMark _ e ih =>
    cases k with
    | app g _ => exact g.partialHead.elim
    | funMark j _ => rw [ih j]
    | argMark a b => exact (different e a b).elim
  | argMark a b =>
    cases k with
    | app g _ => exact g.partialHead.elim
    | funMark _ e => exact (different e a b).elim
    | argMark => rfl

theorem Read.rename (h : Read d n p q) {f : Nat → Nat}
    (mark : Higher n m f) (a : ∀ i, i < n → f i < m) : Read d m (ren f p) (ren f q) := by
  induction h generalizing m f with
  | name i => exact .name (a _ i)
  | abs _ ih =>
    apply Read.abs
    apply ih (f:=up f) mark.more
    intro i j
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (a i (Nat.lt_of_succ_lt_succ j))
  | app _ _ l r => exact .app (l mark a) (r mark a)
  | funMark _ e ih =>
    simp only [ren,mark.atMark]
    apply Read.funMark (ih mark a)
    simpa only [ren,renOver mark.next] using e.map (ren f) (fun g => g.rename _)
  | argMark i e =>
    simp only [ren,mark.atMark,mark.next.atMark]
    apply Read.argMark
    · simpa only [fixedRen (show Closed ident by simp [Closed,ident])] using i.map (ren f) (fun g => g.rename _)
    · simpa only [renOver mark.next] using e.map (ren f) (fun g => g.rename _)

theorem Read.subst (h : Read d n p q) {σ τ : Env} (mark : Above n m σ)
    (first : τ n = v m) (other : τ (n+1) = v (m+1))
    (a : ∀ i, i < n → Read d m (σ i) (τ i)) : Read d m (sub σ p) (sub τ q) := by
  induction h generalizing m σ τ with
  | name i => exact a _ i
  | abs _ ih =>
    apply Read.abs
    apply ih (σ:=ext σ) (τ:=ext τ) mark.more
      (by simp [ext,first]) (by simp [ext,other])
    intro i j
    cases i with
    | zero => exact .name (Nat.zero_lt_succ _)
    | succ i =>
      exact (a i (Nat.lt_of_succ_lt_succ j)).rename (f:=Nat.succ) (higherSucc m) (fun _ h => Nat.succ_lt_succ h)
  | app _ _ l r => exact .app (l mark first other a) (r mark first other a)
  | funMark _ e ih =>
    simp only [sub,mark.atMark,first]
    apply Read.funMark (ih mark first other a)
    simpa only [sub,subOver mark.next] using e.inst σ
  | argMark i e =>
    simp only [sub,mark.atMark,other]
    apply Read.argMark
    · simpa only [fixed (show Closed ident by simp [Closed,ident])] using i.inst σ
    · simpa only [subOver mark.next] using e.inst σ

theorem Read.beta (b : Read d (n+1) p q) (j : Read d n r s) :
    Read d n (sub (one r) p) (sub (one s) q) := by
  apply b.subst (σ:=one r) (τ:=one s) (m:=n) (aboveOne _ _) rfl rfl
  intro i l
  cases i with
  | zero => exact j
  | succ i => exact .name (Nat.lt_of_succ_lt_succ l)

theorem Read.step (h : Read d n p q) (j : Par p r) : ∃ s, Read d n r s ∧ Par q s := by
  induction h generalizing r with
  | name a => cases j; exact ⟨_,.name a,.var _⟩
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
      cases f with
      | abs f =>
        cases g with
        | abs g => exact ⟨_,f.beta h,.beta g k⟩
  | funMark _ e ih =>
    cases j with
    | app x y =>
      cases x with
      | app a b =>
        cases a
        obtain ⟨_,h,k⟩ := ih b
        have w := y.conv.symm.trans (e.trans ((b.conv.app (.refl _)).app b.conv))
        exact ⟨_,.funMark h w,.app (idle _) k⟩
  | argMark i e =>
    cases j with
    | app x y =>
      cases x with
      | app a b =>
        cases a
        exact ⟨_,.argMark (b.conv.symm.trans i) (y.conv.symm.trans e),idle _⟩

theorem Read.run (h : Read d n p q) (j : Run i p r) : ∃ s, Read d n r s ∧ Run i q s := by
  induction j generalizing q with
  | nil => exact ⟨_,h,.nil⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.step a
    obtain ⟨_,w,z⟩ := ih u
    exact ⟨_,w,.step v z⟩

theorem Read.reflect (h : Read d n p q) (k : Read d n r s) (e : p ≈β r) : q ≈β s := by
  obtain ⟨_,_,_,l,g⟩ := e
  obtain ⟨_,a,b⟩ := h.run l
  obtain ⟨_,u,v⟩ := k.run g
  cases a.unique u
  exact b.conv.trans v.conv.symm

theorem Read.plain (h : Scope n p) : Read d n p p := by
  induction p generalizing n with
  | v => exact .name h
  | lam _ ih => exact .abs (ih h)
  | ap _ _ l r => exact .app (l h.1) (r h.2)

end FrontierResearch.Hierarchy.Colour
