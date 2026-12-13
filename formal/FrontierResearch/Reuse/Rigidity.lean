import FrontierResearch.Candidates

/-! Reuse is a direct equivalence at X. We compare all β-normal
inputs, hence the two η-expansions used below are legal tests. -/
namespace FrontierResearch.Reuse
open T Plotkin Rows Diagram Probe Candidate
local infixl:72 " ⬝ " => T.ap

def SameX (m : Nat) (c : Env) (x : T) :=
  ∀ p q, Input m p → Input m q →
    (Solves (wrap m p) (wrap m q) x ↔ Enc m c p q x)

def Separates (m : Nat) (x : T) :=
  ∀ p q, Input m p → Input m q → Solves (wrap m p) (wrap m q) x → p = q

theorem SameX.point {m c x} (h : SameX m c x) (hc : Markers m c) (hx : Closed x) :
    Point Closed m c x := by
  intro p q u w a b d f eq
  exact (h p q a b).trans ((codes hc a b x).trans ((eq x hx).trans
    ((codes hc d f x).symm.trans (h u w d f).symm)))

theorem SameX.read {n c x p q} (h : SameX (n+1) c x)
    (a : Input (n+1) p) (b : Input (n+1) q) :
    sub (row n x) p ≈β sub (row n x) q ↔
    sub (fun i => x ⬝ c i) p ≈β sub (fun i => x ⬝ c i) q :=
  originalRow.symm.trans ((h p q a b).trans (encoded a b fun _ _ => .refl _))

theorem expand {x p} (e : x ≈β lam p) : x ≈β eta x :=
  e.trans ((etaLam p).symm.trans (etaCongr e.symm))

/-- If a single argument changes whether a lambda can be exposed,
the term has a head normal form. The arguments in that form may diverge. -/
theorem switch {x u w p} (e : x ≈β lam p)
    (a : ¬ Rigid (x ⬝ u)) (b : Rigid (x ⬝ w)) : HasHead x := by
  have step (z) : x ⬝ z ≈β sub (one z) p :=
    (e.app (.refl _)).trans (Par.beta (idle _) (idle _)).conv
  have r : Rigid p := by
    intro t h
    exact b _ ((step w).trans (h.inst (one w)))
  have g : ¬ Rigid (sub (one u) p) := fun j => a (transport (step u) j)
  obtain ⟨i,xs,l⟩ := changes r g
  cases i with
  | zero => exact ⟨1,0,xs,by decide,e.trans l.abs⟩
  | succ i =>
    have j := l.inst (one u)
    rw [stackMap] at j
    exact (g (transport j (stackRigid (rigidVar i) _))).elim

/-- Compare b t with b (λz.t z), where t is a prefix variable. -/
theorem SameX.test {n c x} (h : SameX (n+2) c x) {i} (hi : i < n+2) :
    (v n ⬝ row (n+1) x i ≈β v n ⬝ eta (row (n+1) x i)) ↔
    (x ⬝ c n ⬝ (x ⬝ c i) ≈β x ⬝ c n ⬝ eta (x ⬝ c i)) := by
  have a : Input (n+2) (v n ⬝ v i) := by simp [Input,Neutral,Head,hi]
  have b : Input (n+2) (v n ⬝ eta (v i)) := by
    simp [Input,Neutral,Head,eta,Trace.wk,hi]
  simpa only [sub,subEta,tail (show n < n+1 by omega)] using h.read a b

theorem SameX.second {n c x} (h : SameX (n+2) c x) : Rigid (x ⬝ c n) := by
  intro t e
  have j := (h.test (show n < n+2 by omega)).mpr ((Conv.refl _).app (expand e))
  rw [tail (by omega)] at j
  exact rigidVar n _ (cancel (rigidVar _) (rigidVar _) j).2

theorem SameX.rigid {n c x} (h : SameX (n+2) c x)
    (hc : Markers (n+2) c) (hx : Closed x) : Rigid x := by
  intro p e
  have a : ¬ Rigid (x ⬝ c (n+1)) := by
    have j := h.test (show n+1 < n+2 by omega)
    rw [first hx] at j
    intro bad
    exact bad _ (cancel h.second h.second (j.mp ((Conv.refl _).app (expand e)))).2
  exact headLoss hc hx (switch e a h.second) (h.point hc hx)

theorem Separates.rigid {n x} (h : Separates (n+2) x) (hx : Closed x) : Rigid x := by
  intro p e
  have a : Input (n+2) (v n ⬝ v (n+1)) := by simp [Input,Neutral,Head]
  have b : Input (n+2) (v n ⬝ eta (v (n+1))) := by simp [Input,Neutral,Head,eta,Trace.wk]
  have j := h _ _ a b (originalRow.mpr (by
    simp only [sub,subEta,first hx]
    exact (Conv.refl _).app (expand e)))
  cases (ap.inj j).2

end FrontierResearch.Reuse
