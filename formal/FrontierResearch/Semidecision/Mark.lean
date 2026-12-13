import FrontierResearch.ProbeLimits

/-! A closed rigid head can mark every free variable simultaneously.
The last argument is still a free variable, so the marks can be removed
uniquely even after arbitrary reductions inside them. -/
namespace FrontierResearch.Semi
open T Probe
open Rows (Rigid)
local infixl:72 " ⬝ " => T.ap

def Stable (t : T) := ∀ s, Rigid (sub s t)

inductive Mark : Nat → T → T → Prop where
  | bound : i < d → Mark d (v i) (v i)
  | tag : d ≤ i → Stable z → Mark d (v i) (z ⬝ v i)
  | app : Mark d p q → Mark d a b → Mark d (p ⬝ a) (q ⬝ b)
  | abs : Mark (d+1) p q → Mark d (lam p) (lam q)

theorem Mark.unique {d p q t} (h : Mark d p t) (j : Mark d q t) : p = q := by
  induction h generalizing q with
  | bound => cases j; rfl
  | tag k _ =>
    cases j with
    | tag => rfl
    | app _ r => cases r; omega
  | app _ r f a =>
    cases j with
    | tag => cases r; omega
    | app l t => rw [f l,a t]
  | abs _ b => cases j with | abs g => exact congrArg lam (b g)

theorem Mark.rename {d p q} (h : Mark d p q) {e} {r : Nat → Nat}
    (k : ∀ i, i < d ↔ r i < e) : Mark e (ren r p) (ren r q) := by
  induction h generalizing e r with
  | bound l => exact .bound ((k _).mp l)
  | @tag _ i z l s =>
    apply Mark.tag (show e ≤ r i by have := k i; omega)
    intro a
    rw [subRen]
    exact s _
  | app _ _ f a => exact .app (f k) (a k)
  | abs _ ih =>
    apply Mark.abs
    apply ih
    intro i
    cases i with
    | zero => simp [up]
    | succ i => simpa [up] using k i

theorem Mark.inst {d p q} (h : Mark d p q) {e s t}
    (keep : ∀ i, d ≤ i → ∃ j, e ≤ j ∧ s i = v j ∧ t i = v j)
    (ok : ∀ i, i < d → Mark e (s i) (t i)) : Mark e (sub s p) (sub t q) := by
  induction h generalizing e s t with
  | bound l => exact ok _ l
  | @tag _ i z l a =>
    obtain ⟨j,k,b,g⟩ := keep i l
    simp only [sub,b,g]
    apply Mark.tag k
    intro u
    rw [subSub]
    exact a _
  | app _ _ f a => exact .app (f keep ok) (a keep ok)
  | abs _ ih =>
    apply Mark.abs
    apply ih
    · intro i hi
      cases i with
      | zero => omega
      | succ i =>
        obtain ⟨j,b,l,k⟩ := keep i (by omega)
        exact ⟨j+1,by omega,by simp [ext,l],by simp [ext,k]⟩
    · intro i hi
      cases i with
      | zero => exact .bound (Nat.zero_lt_succ _)
      | succ i => exact (ok i (by omega)).rename (r:=Nat.succ) (by intros; omega)

theorem Mark.step {d p q r} (h : Mark d p q) (j : Par q r) :
    ∃ u, Par p u ∧ Mark d u r := by
  induction j generalizing d p with
  | var => exact ⟨_,idle _,h⟩
  | abs _ f =>
    cases h with
    | abs a =>
      obtain ⟨_,b,c⟩ := f a
      exact ⟨_,.abs b,.abs c⟩
  | app l r f a =>
    cases h with
    | tag i s =>
      cases r
      exact ⟨_,idle _,.tag i fun t => transport (l.conv.inst t).symm (s t)⟩
    | app b c =>
      obtain ⟨_,i,k⟩ := f b
      obtain ⟨_,u,w⟩ := a c
      exact ⟨_,.app i u,.app k w⟩
  | beta _ _ f a =>
    cases h with
    | tag _ s => exact (s v _ (.refl _)).elim
    | app l r =>
      cases l with
      | abs b =>
        obtain ⟨_,i,k⟩ := f b
        obtain ⟨_,u,w⟩ := a r
        refine ⟨_,.beta i u,k.inst ?_ ?_⟩
        · intro j hj
          cases j with
          | zero => omega
          | succ j => exact ⟨j,by omega,rfl,rfl⟩
        · intro j hj
          cases j with
          | zero => exact w
          | succ j => exact .bound (Nat.lt_of_succ_lt_succ hj)

theorem Mark.path {d n p q r} (h : Mark d p q) (j : Run n q r) :
    ∃ u, p ≈β u ∧ Mark d u r := by
  induction j generalizing p with
  | nil => exact ⟨_,.refl _,h⟩
  | step a _ ih =>
    obtain ⟨_,e,i⟩ := h.step a
    obtain ⟨_,b,l⟩ := ih i
    exact ⟨_,e.conv.trans b,l⟩

def paint (z : T) : Env := fun i => z ⬝ v i

theorem marked {z} (cl : Closed z) (r : Rigid z) (p) : Mark 0 p (sub (paint z) p) := by
  have init {s : Env} {d} (g : ∀ i, Mark d (v i) (s i)) : Mark d p (sub s p) := by
    induction p generalizing d s with
    | v => exact g _
    | ap _ _ f a => exact .app (f g) (a g)
    | lam _ b =>
      apply Mark.abs
      apply b
      intro i
      cases i with
      | zero => exact .bound (Nat.zero_lt_succ _)
      | succ i => exact (g i).rename (r:=Nat.succ) (by intros; omega)
  exact init fun i => .tag (Nat.zero_le _) (by intro s; rw [fixed cl]; exact r)

theorem reflect {z} (cl : Closed z) (r : Rigid z) (p q) :
    sub (paint z) p ≈β sub (paint z) q ↔ p ≈β q := by
  constructor
  · rintro ⟨_,_,_,l,t⟩
    obtain ⟨_,e,i⟩ := (marked cl r p).path l
    obtain ⟨_,g,j⟩ := (marked cl r q).path t
    rw [i.unique j] at e
    exact e.trans g.symm
  · exact fun e => e.inst _

end FrontierResearch.Semi
