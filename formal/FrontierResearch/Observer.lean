import FrontierResearch.Universal
/-!
Passive names accept a bounded number of arguments and keep a stack.
The continuation sent at the first unused position recovers the arity.
-/
namespace FrontierResearch.Observe
open T Plotkin Trace Rows
local infixl:72 " ⬝ " => T.ap

theorem rise {n x} (h : Scope n x) : Scope (n+1) (wk x) :=
  scopeRen h fun _ e => Nat.succ_lt_succ e

theorem pairScope {n s x} (h : Scope n s) (j : Scope n x) : Scope n (pair s x) :=
  ⟨⟨Nat.zero_lt_succ _,rise h⟩,rise j⟩

def pile : Nat → T → T
  | 0,s => lam (v 0 ⬝ wk s)
  | n+1,s => lam (pile n (pair (wk s) (v 0)))

theorem pileScope {m s} (h : Scope m s) (n) : Scope m (pile n s) := by
  induction n generalizing m s with
  | zero => exact ⟨Nat.zero_lt_succ _,rise h⟩
  | succ _ ih => exact ih (pairScope (rise h) (Nat.zero_lt_succ _))

theorem subPile (a n s) : sub a (pile n s) = pile n (sub a s) := by
  induction n generalizing a s <;> simp only [pile,sub,subPair,throughWk,ext, *]

theorem pushPile (n s x) : pile (n+1) s ⬝ x ≈β pile n (pair s x) := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subPile,subPair,dropWk]
  exact .refl _

theorem endPile (s x) : pile 0 s ⬝ x ≈β x ⬝ s := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [sub,dropWk]
  exact .refl _

def pop : Nat → T → T
  | 0, x => x
  | j+1,x => pop j (x ⬝ konst)

def skip : Nat → T → T
  | 0, x => x
  | j+1,x => konst ⬝ skip j x

theorem popEq {x y} (h : x ≈β y) (j) : pop j x ≈β pop j y := by
  induction j generalizing x y with
  | zero => exact h
  | succ _ ih => exact ih (h.app (.refl _))

theorem skipRun (j x s) : feed j (skip j x) s ≈β x := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    have k := full 2 (v 1) (push (s j) (one (skip j x)))
    exact (feedEq (n:=j) (a:=s) (b:=s) k (fun _ _ => .refl _)).trans ih

def pad (k : Nat) (f : Env) (i : Nat) :=
  lam (skip i (wk (f i) ⬝ pop (k-i) (v 0)))

theorem padClosed {k f} (h : ∀ i, Closed (f i)) (i) : Closed (pad k f i) := by
  have popS (j) {x} (a : Scope 1 x) : Scope 1 (pop j x) := by
    induction j generalizing x with
    | zero => exact a
    | succ _ ih => exact ih ⟨a,by simp [konst]⟩
  have skipS (j) {x} (a : Scope 1 x) : Scope 1 (skip j x) := by
    induction j with
    | zero => exact a
    | succ _ ih => exact ⟨by simp [konst],ih⟩
  exact skipS i ⟨rise (h _),popS _ (by simp)⟩

theorem padRun (k f i x) : pad k f i ⬝ x ≈β skip i (f i ⬝ pop (k-i) x) := by
  have p (j t) : sub (one x) (pop j t) = pop j (sub (one x) t) := by
    induction j generalizing t <;> simp [pop, *,konst,ext]
  have q (j t) : sub (one x) (skip j t) = skip j (sub (one x) t) := by
    induction j <;> simp [skip, *,konst,ext]
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [q,sub,p,dropWk]
  exact .refl _

/-- Exactly j padding entries, a continuation, then p entries to ignore. -/
theorem recover {k p} (f : Env) (j s) (hj : p+j ≤ k) :
    feed (p+j+1) (pile j s) (pad k f) ≈β
      f p ⬝ pop (k-p-j) s := by
  induction j generalizing s with
  | zero =>
    have e := (endPile s (pad k f p)).trans (padRun k f p s)
    exact (feedEq (n:=p) (a:=pad k f) (b:=pad k f) e (fun _ _ => .refl _)).trans
      (skipRun ..)
  | succ j ih =>
    let d := pad k f (p+j+1)
    apply Conv.trans (feedEq (n:=p+j+1) (a:=pad k f) (b:=pad k f)
      (pushPile j s d) (fun _ _ => .refl _))
    apply Conv.trans (ih (pair s d) (by omega))
    rw [show k-p-j = k-p-(j+1)+1 by omega,pop]
    exact (Conv.refl _).app (popEq (firstOf ..) _)

theorem inspect {k p} (hp : p ≤ k) (f : Env) (s) :
    feed (k+1) (pile (k-p) s) (pad k f) ≈β f p ⬝ s := by
  have e := recover (k:=k) (p:=p) f (k-p) s (by omega)
  rw [show p+(k-p) = k by omega,Nat.sub_self] at e
  exact e

end FrontierResearch.Observe
