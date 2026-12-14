import FrontierResearch.Hierarchy.PointSleeve
import FrontierResearch.Opening

/-! Lift reductions of an arbitrary context after filling all holes with
rigid terms. Each occurrence may reduce its argument independently. -/
namespace FrontierResearch.Hierarchy.Seeds
open T Rows Trace Universal Observe
local infixl:72 " ⬝ " => T.ap

def Hard (σ : Env) := ∀ i, Rigid (σ i)

inductive Fill : Env → T → T → Prop where
  | slot {σ : Env} {i k t} : Run k (σ i) t → Fill σ (v i) t
  | app {σ : Env} {f a g b} : Fill σ f g → Fill σ a b → Fill σ (f ⬝ a) (g ⬝ b)
  | abs {σ : Env} {p q} : Fill (ext σ) p q → Fill σ (lam p) (lam q)

variable {p q t u : T} {n i k : Nat} {σ τ : Env}

theorem Hard.more (h : Hard σ) : Hard (ext σ) := by
  intro i
  cases i with
  | zero => exact rigidVar _
  | succ i => exact Windowed.wkHard (h i)

theorem backRen {r} (h : Run n (ren r p) q) : ∃ t, Run n p t ∧ q = ren r t := by
  induction n generalizing p with
  | zero => cases h; exact ⟨_,.nil,rfl⟩
  | succ n ih =>
    cases h with
    | step j e =>
      obtain ⟨t,k,rfl⟩ := unren j
      obtain ⟨s,a,b⟩ := ih e
      exact ⟨s,.step k a,b⟩

theorem nameRun (h : Run n (v i) p) : p = v i := by
  induction n generalizing p with
  | zero => cases h; rfl
  | succ n ih =>
    cases h with
    | step j e => cases j; exact ih e

theorem Fill.start (σ p) : Fill σ p (sub σ p) := by
  induction p generalizing σ with
  | v => exact .slot .nil
  | ap _ _ l r => exact .app (l _) (r _)
  | lam _ f => exact .abs (f _)

theorem Fill.value (h : Fill σ p q) : sub σ p ≈β q := by
  induction h with
  | slot e => exact e.conv
  | app _ _ l r => exact l.app r
  | abs _ ih => exact ih.abs

theorem Fill.renaming (h : Fill σ p q) {r} (j : ∀ i, ren r (σ i) = τ (r i)) :
    Fill τ (ren r p) (ren r q) := by
  induction h generalizing τ r with
  | @slot _ i _ _ e =>
    apply Fill.slot (k:=_)
    rw [← j i]
    exact e.map _ (fun s => s.rename _)
  | app _ _ l b => exact .app (l j) (b j)
  | abs _ ih =>
    apply Fill.abs
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => simp only [ext,up,← j,renRen]

theorem Fill.shift (h : Fill σ p q) : Fill (ext σ) (wk p) (wk q) :=
  h.renaming (fun _ => rfl)

def Fits (σ τ l r : Env) :=
  ∀ i k t, Run k (σ i) t → Fill τ (l i) (sub r t)

theorem Fits.more {l r} (h : Fits σ τ l r) : Fits (ext σ) (ext τ) (ext l) (ext r) := by
  intro i k t e
  cases i with
  | zero =>
    rw [nameRun e]
    exact .slot .nil
  | succ i =>
    obtain ⟨u,a,rfl⟩ := backRen (p:=σ i) (r:=Nat.succ) e
    rw [← show wk u = ren Nat.succ u from rfl,throughWk]
    exact (h i k u a).shift

theorem Fill.substitute (h : Fill σ p q) {l r} (j : Fits σ τ l r) :
    Fill τ (sub l p) (sub r q) := by
  induction h generalizing τ l r with
  | slot e => exact j _ _ _ e
  | app _ _ f a => exact .app (f j) (a j)
  | abs _ ih => exact .abs (ih j.more)

theorem Fill.contract (h : Fill (ext σ) p q) (a : Fill σ t u) :
    Fill σ (sub (one t) p) (sub (one u) q) := by
  apply h.substitute
  intro i k v' e
  cases i with
  | zero => rw [nameRun e]; exact a
  | succ i =>
    obtain ⟨x,b,rfl⟩ := backRen (p:=σ i) (r:=Nat.succ) e
    rw [← show wk x = ren Nat.succ x from rfl,dropWk]
    exact .slot b

theorem Fill.step (h : Fill σ p q) (c : Hard σ) (e : Par q t) :
    ∃ u, Par p u ∧ Fill σ u t := by
  induction h generalizing t with
  | slot b => exact ⟨_,.var _,.slot (b.cat (.step e .nil))⟩
  | abs _ ih =>
    cases e with
    | abs j =>
      obtain ⟨_,l,r⟩ := ih c.more j
      exact ⟨_,.abs l,.abs r⟩
  | app hf _ f a =>
    cases e with
    | app j k =>
      obtain ⟨_,b,d⟩ := f c j
      obtain ⟨_,u,w⟩ := a c k
      exact ⟨_,.app b u,.app d w⟩
    | beta j k =>
      obtain ⟨_,b,d⟩ := f c (.abs j)
      obtain ⟨_,u,w⟩ := a c k
      cases hf with
      | slot e => exact (c _ _ e.conv).elim
      | abs =>
        cases b with
        | abs b =>
          cases d with
          | abs d => exact ⟨_,.beta b u,d.contract w⟩

theorem liftRun (h : Hard σ) (e : Run n (sub σ p) t) :
    ∃ u, Run n p u ∧ Fill σ u t := by
  suffices ∀ {q}, Fill σ p q → Run n q t → ∃ u, Run n p u ∧ Fill σ u t from
    this (Fill.start ..) e
  clear e
  intro q f z
  induction z generalizing p with
  | nil => exact ⟨_,.nil,f⟩
  | step j _ ih =>
    obtain ⟨_,a,b⟩ := f.step h j
    obtain ⟨_,l,r⟩ := ih b
    exact ⟨_,.step a l,r⟩

end FrontierResearch.Hierarchy.Seeds
