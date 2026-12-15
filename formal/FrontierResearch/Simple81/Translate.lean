import FrontierResearch.Rows

/-! A β-preserving translation. A pair supplies both raw data for
a neutral head and the implementation of a call. See C200. -/
namespace FrontierResearch.Simple81
open T Trace Plotkin
local infixl:72 " ⬝ " => T.ap

def raw (p : T) := p ⬝ konst
def call (p q : T) := p ⬝ second ⬝ q

/-- λd r k. k r (λp. d d (r (p K))). -/
def dispatch :=
  lam (lam (lam (v 0 ⬝ v 1 ⬝ lam (v 3 ⬝ v 3 ⬝ (v 2 ⬝ raw (v 0))))))
def box (t : T) := dispatch ⬝ dispatch ⬝ t

/-- Supply the bound argument as raw data under the first projection. -/
def supply : Env
  | 0 => box (v 0)
  | i+1 => v (i+1)

def bindTerm (p : T) := pair (lam (raw (sub supply p))) (lam p)

def tr : T → T
  | v i => v i
  | ap p q => call (tr p) (tr q)
  | lam p => bindTerm (tr p)

theorem beta (t a) : lam t ⬝ a ≈β sub (one a) t :=
  (Par.beta (idle _) (idle _)).conv

theorem subBox (s t) : sub s (box t) = box (sub s t) := rfl
theorem renBox (r t) : ren r (box t) = box (ren r t) := rfl
theorem subRaw (s t) : sub s (raw t) = raw (sub s t) := rfl
theorem subCall (s p q) : sub s (call p q) = call (sub s p) (sub s q) := rfl

theorem callCongr {p q u w} (e : p ≈β q) (h : u ≈β w) :
    call p u ≈β call q w := (e.app (.refl _)).app h

theorem boxCongr {x y} (h : x ≈β y) : box x ≈β box y := (Conv.refl _).app h

theorem pairCongr {x y a b} (h : x ≈β y) (g : a ≈β b) :
    pair x a ≈β pair y b :=
  (((Conv.refl _).app (h.map wk (fun j => j.rename _))).app
    (g.map wk (fun j => j.rename _))).abs

theorem unfoldBox (t) :
    box t ≈β pair t (lam (box (wk t ⬝ raw (v 0)))) := by
  unfold box
  refine ((beta _ dispatch).app (.refl t)).trans ?_
  change (lam (pair (v 0) (lam (box (v 1 ⬝ raw (v 0)))))) ⬝ t ≈β _
  apply Conv.trans (beta ..)
  rw [subPair]
  exact .refl _

theorem rawBox (t) : raw (box t) ≈β t :=
  ((unfoldBox t).app (.refl _)).trans (firstOf ..)

theorem callBox (t p) : call (box t) p ≈β box (t ⬝ raw p) := by
  refine ((((unfoldBox t).app (.refl _)).trans (secondOf ..)).app
    (.refl p)).trans ((beta ..).trans ?_)
  rw [subBox,sub,dropWk]
  exact .refl _

theorem callBind (p q) : call (bindTerm p) q ≈β sub (one q) p :=
  ((secondOf _ _).app (.refl _)).trans (beta ..)

theorem supplyWk (t) : sub supply (wk t) = wk t := by
  rw [wk,subRen,← subId (ren Nat.succ t),subRen]; rfl

theorem subBind (s p) : sub s (bindTerm p) = bindTerm (sub (ext s) p) := by
  have comm : sub (ext s) (sub supply p) = sub supply (sub (ext s) p) := by
    rw [subSub,subSub]
    apply congrArg (fun σ => sub σ p)
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change wk (s i) = sub supply (wk (s i))
      exact (supplyWk _).symm
  simp only [bindTerm,subPair,sub,subRaw,comm]

theorem asRen (r p) : ren r p = sub (fun i => v (r i)) p := by
  rw [← subId (ren r p),subRen]

theorem trRen (r t) : tr (ren r t) = ren r (tr t) := by
  induction t generalizing r with
  | v => rfl
  | ap _ _ f a => simp only [ren,tr,f,a]; rfl
  | lam t ih =>
    rw [ren,tr,tr,ih,asRen,asRen r,subBind]
    have e : ext (fun i => v (r i)) = fun i => v (up r i) := by
      funext i; cases i <;> rfl
    rw [e]

theorem trSub (s t) : tr (sub s t) = sub (fun i => tr (s i)) (tr t) := by
  induction t generalizing s with
  | v => rfl
  | ap _ _ f a => simp only [sub,tr,f,a]; rfl
  | lam t ih =>
    rw [sub,tr,tr,ih,subBind]
    have e : (fun i => tr (ext s i)) = ext (fun i => tr (s i)) := by
      funext i; cases i with
      | zero => rfl
      | succ => exact trRen _ _
    rw [e]

theorem preserve {p q} (h : p ≈β q) : tr p ≈β tr q := by
  replace h := beta_iff.mpr h
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ g j => exact g.trans j
  | app _ _ g j => exact callCongr g j
  | abs _ ih => exact pairCongr (((ih.inst _).app (.refl _)).abs) ih.abs
  | @beta p q =>
    rw [tr,tr,trSub]
    have e : (fun i => tr (one q i)) = one (tr q) := by funext i; cases i <;> rfl
    rw [e]
    exact callBind ..

theorem trScope {n p} (h : Scope n p) : Scope n (tr p) := by
  induction p generalizing n with
  | v => exact h
  | ap _ _ f a => exact ⟨⟨f h.1,by simp [Scope,second]⟩,a h.2⟩
  | lam p ih =>
    have e := ih h
    have c : Scope (n+1) (sub supply (tr p)) := by
      apply scopeSub e
      intro i b
      cases i with
      | zero => simp [supply,box,dispatch,raw,konst]
      | succ => exact b
    have g : Scope n (lam (raw (sub supply (tr p)))) := ⟨c,by simp [konst]⟩
    have j : Scope n (lam (tr p)) := e
    exact ⟨⟨Nat.zero_lt_succ _,scopeRen g (fun _ a => Nat.succ_lt_succ a)⟩,
      scopeRen j (fun _ a => Nat.succ_lt_succ a)⟩

end FrontierResearch.Simple81
