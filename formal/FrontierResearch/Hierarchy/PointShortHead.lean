import FrontierResearch.Hierarchy.PointContextErase

/-! Expansion only at the distinguished head with fewer than d
arguments. The expansion may continue inside its own new binder. -/
namespace FrontierResearch.Hierarchy.Saturation
open T Trace
local infixl:72 " ⬝ " => T.ap

inductive AtHead (n : Nat) : Nat → T → Prop where
  | start : AtHead n 0 (v n)
  | next {k p} : AtHead n k p → (a : T) → AtHead n (k+1) (p ⬝ a)

inductive Insert (d : Nat) : Nat → T → T → Prop where
  | name {n} (i) : Insert d n (v i) (v i)
  | app {n p q a b} : Insert d n p q → Insert d n a b → Insert d n (p ⬝ a) (q ⬝ b)
  | abs {n p q} : Insert d (n+1) p q → Insert d n (lam p) (lam q)
  | pad {n p q k} : AtHead n k p → k < d → Insert d (n+1) (wk p ⬝ v 0) q →
      Insert d n p (lam q)

variable {d n m k j : Nat} {p q a b : T}

theorem AtHead.neutral (e : AtHead n k p) : Head p := by
  cases e <;> simp [Head]

theorem AtHead.rename (e : AtHead n k p) (f) : AtHead (f n) k (ren f p) := by
  induction e with
  | start => exact .start
  | next _ _ ih => exact .next ih _

theorem AtHead.subst (e : AtHead n k p) {σ : Env} (h : σ n = v m) :
    AtHead m k (sub σ p) := by
  induction e with
  | start => rw [sub,h]; exact .start
  | next _ _ ih => exact .next ih _

theorem AtHead.step (e : AtHead n k p) (h : Par p q) : AtHead n k q := by
  induction e generalizing q with
  | start => cases h; exact .start
  | next f _ ih =>
    cases h with
    | app x _ => exact .next (ih x) _
    | beta => exact (f.neutral _ rfl).elim

theorem AtHead.count (e : AtHead n k p) (h : AtHead n j p) : k = j := by
  induction e generalizing j with
  | start => cases h; rfl
  | next _ _ ih =>
    cases h with
    | next g _ => exact congrArg Nat.succ (ih g)

theorem Insert.same (p) (d n) : Insert d n p p := by
  induction p generalizing n with
  | v => exact .name _
  | ap _ _ f x => exact .app (f _) (x _)
  | lam _ h => exact .abs (h _)

theorem Insert.rename (h : Insert d n p q) (f : Nat → Nat) :
    Insert d (f n) (ren f p) (ren f q) := by
  induction h generalizing f with
  | name => exact .name _
  | app _ _ l r => exact .app (l _) (r _)
  | abs _ ih => exact .abs (ih (up f))
  | pad e w _ ih =>
    apply Insert.pad (e.rename _) w
    simpa only [ren,up,wk,renRen] using ih (up f)

theorem Insert.subst (h : Insert d n p q) {σ τ : Env}
    (e : σ n = v m) (a : ∀ i, Insert d m (σ i) (τ i)) :
    Insert d m (sub σ p) (sub τ q) := by
  have extPair {m} {σ τ : Env} (a : ∀ i, Insert d m (σ i) (τ i)) :
      ∀ i, Insert d (m+1) (ext σ i) (ext τ i) := by
    intro i
    cases i with
    | zero => exact .name _
    | succ i => exact (a i).rename Nat.succ
  induction h generalizing σ τ m with
  | name i => exact a i
  | app _ _ l r => exact .app (l e a) (r e a)
  | abs _ ih => exact .abs (ih (σ:=ext σ) (by simp [ext,e]) (extPair a))
  | pad g w _ ih =>
    apply Insert.pad (g.subst e) w
    simpa only [sub,throughWk,ext] using ih (σ:=ext σ) (m:=m+1) (by simp [ext,e]) (extPair a)

theorem Insert.beta (h : Insert d (n+1) p q) (g : Insert d n a b) :
    Insert d n (sub (one a) p) (sub (one b) q) := by
  apply h.subst (by rfl)
  intro i
  cases i with
  | zero => exact g
  | succ => exact .name _

end FrontierResearch.Hierarchy.Saturation
