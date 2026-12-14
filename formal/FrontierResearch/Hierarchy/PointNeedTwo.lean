import FrontierResearch.Hierarchy.PointLiteral

/-! Two probes really can be needed, even for a promise on the
left residual alone that it is normal with no closed subterm. -/
namespace FrontierResearch.Hierarchy.Permanent
open T Rows Trace Plotkin Candidate DeedProbe
local infixl:72 " ⬝ " => T.ap

def Bare (p : T) := Normal p ∧ ∀ t, Closed t → ¬ Has t p
def hook (b : T) := b ⬝ lam (v 0 ⬝ wk b)
def withHead (a b : T) := b ⬝ lam (wk a ⬝ (v 0 ⬝ wk b))

variable {n : Nat} {a b p t : T} {c : Env}

theorem bareName (n) : Bare (v n) := by
  refine ⟨trivial,?_⟩
  intro _ h k
  cases k
  exact Nat.not_lt_zero _ h

theorem bareHook (n) : Bare (hook (v n)) := by
  refine ⟨by simp [hook,Head],?_⟩
  intro _ h k
  cases k with
  | here => exact Nat.not_lt_zero _ h.1
  | left k => exact (bareName n).2 _ h k
  | right k =>
    cases k with
    | here => simp [Closed,wk] at h
    | under k =>
      cases k with
      | here => exact Nat.not_lt_zero _ h.1
      | left k => exact (bareName 0).2 _ h k
      | right k => exact (bareName _).2 _ h k

theorem Bare.absent (h : Bare p) (c : Closed t) : Absent t p := by
  intro i q j
  induction i generalizing q with
  | zero => cases j; exact h.2 _ c
  | succ _ ih =>
    cases j with
    | step a b => rw [still h.1 a] at b; exact ih b

theorem Bare.missing (h : Bare p) (c : Closed t) : ¬ Persistent t p := by
  rintro ⟨_,_,a,b⟩
  exact h.absent c a (b .nil)

theorem subHook (σ b) : sub σ (hook b) = hook (sub σ b) := by
  simp only [hook,sub,throughWk]; rfl

theorem subWithHead (σ a b) :
    sub σ (withHead a b) = withHead (sub σ a) (sub σ b) := by
  simp only [withHead,sub,throughWk]; rfl

theorem atHook (b) : hook b ≈β withHead ident b :=
  (Conv.refl _).app (Rows.identity _).symm.abs

theorem fixes (r : Rigid b) (e : hook b ≈β withHead a b) (t) : a ⬝ t ≈β t := by
  have g := (wrap_iff 1 _ _).mp (cancel r r e).2
  change v 0 ⬝ wk b ≈β wk a ⬝ (v 0 ⬝ wk b) at g
  have j := g.inst (one (lam (wk t)))
  simp only [sub,dropWk,one] at j
  have k : lam (wk t) ⬝ b ≈β t := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [dropWk]
    exact .refl _
  exact ((Conv.refl a).app k.symm).trans (j.symm.trans k)

theorem impossible (hc : Markers (n+2) c) {s} (cs : Closed s)
    (law : ∀ p q, Input (n+2) p → Input (n+2) q → Bare (sub (row (n+1) ident) p) →
      (Answer (n+1) ident p q ↔ Bit c s p q)) : False := by
  let f := Probe.readings s c
  let b := f 0
  let a := f (n+1)
  have cb : Closed b := ⟨cs,hc.closed _ (Nat.zero_lt_succ _)⟩
  have tail0 := tail (n:=n+1) (i:=0) (by omega) ident
  have read {p q} (j : Input (n+2) p) (k : Input (n+2) q)
      (h : Bare (sub (row (n+1) ident) p)) :
      sub (row (n+1) ident) p ≈β sub (row (n+1) ident) q ↔ sub f p ≈β sub f q :=
    Probe.originalRow.symm.trans ((law p q j k h).trans (Probe.answer hc j k s))
  have name : Input (n+2) (v 0) := by simp [Input,Neutral,Head]
  have r (q) (k : Input (n+2) q) :=
    read name k (by rw [sub,tail0]; exact bareName _)
  have y := r (v (n+1) ⬝ v 0) (by simp [Input,Neutral,Head])
  have z := r (v (n+1) ⬝ eta (v 0)) (by simp [Input,Neutral,Head,eta,wk])
  simp only [sub,tail0,first safeI.1,subEta] at y z
  have rigid : Rigid b := by
    intro p g
    have same : b ≈β eta b := g.trans ((etaLam p).symm.trans (etaCongr g.symm))
    have bad := z.mpr ((y.mp (Rows.identity _).symm).trans ((Conv.refl a).app same))
    exact rigidVar 0 _ (bad.trans (Rows.identity _))
  have e := read (p:=hook (v 0)) (q:=withHead (v (n+1)) (v 0))
    (by simp [Input,Neutral,Head,hook,wk]) (by simp [Input,Neutral,Head,withHead,wk])
    (by rw [subHook,sub,tail0]; exact bareHook _)
  simp only [subHook,subWithHead,sub,tail0,first safeI.1] at e
  have fix := fixes rigid (e.mp (atHook _))
  have d := delaySafe cb
  have hit := r (v (n+1) ⬝ delay b ⬝ ident)
    (by simp [Input,Neutral,Head,bigger d.1,d.2.1,ident])
  simp only [sub,tail0,first safeI.1,fixed d.1,fixed safeI.1] at hit
  have g := hit.mpr (((fix (delay b)).app (.refl _)).trans (force cb)).symm
  have j : v 0 ≈β b := g.trans (((Rows.identity _).app (.refl _)).trans (force cb))
  have h := j.inst (fun _ => ident)
  rw [fixed cb] at h
  exact rigid _ h.symm

end FrontierResearch.Hierarchy.Permanent
