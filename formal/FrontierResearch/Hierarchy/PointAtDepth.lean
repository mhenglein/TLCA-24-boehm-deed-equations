import FrontierResearch.Hierarchy.PointSpineRegion

/-! One use of a long argument list suffices. If a proof under
the assumptions is available at h I ... I and each assumption
passes the expanded test, then the conclusion holds freely. -/
namespace FrontierResearch.Hierarchy.Saturation
open T Trace ContextTest Permanent
local infixl:72 " ⬝ " => T.ap

variable {d n : Nat} {p q t : T} {A : Laws}

theorem putFull (h : Full d n t) (p) : Full d n (putAll t p) := by
  have u : ∀ (p : T) (σ : Env) (n), (∀ i, Full d n (σ i)) → Full d n (sub σ p) := by
    intro a
    induction a with
    | v i => exact fun _ _ e => e i
    | ap a b l r =>
      intro σ m e
      exact .app (l σ m e) (r σ m e)
    | lam _ ih =>
      intro σ m e
      apply Full.abs
      apply ih (ext σ) (m+1)
      intro i
      cases i with
      | zero => exact .name (Nat.zero_ne_add_one _)
      | succ i => exact (e i).rename (f:=Nat.succ) (fun _ k b => k (Nat.succ.inj b))
  exact u _ _ n (fun _ => h)

def ignore : Nat → T → T
  | 0, x => x
  | k+1, x => lam (wk (ignore k x))

theorem ignoreCopies (d x) : copies d (ignore d x) ≈β x := by
  induction d with
  | zero => exact .refl _
  | succ d ih =>
    rw [copyNext,ignore]
    have h := (Par.beta (idle (wk (ignore d x))) (idle ident)).conv
    rw [dropWk] at h
    exact (copyCongr h d).trans ih

theorem unroll (d n p x) :
    sub (fun _ => ignore d x) (putAll (copies d (v n)) p) ≈β putAll x p := by
  simp only [putAll,subSub,copySub,sub]
  exact (ignoreCopies d x).map (fun t => putAll t p) (fun j => (idle p).inst (fun _ => j))

theorem freeAtDepth (f : Frozen t) (a : At A (fstTest t)) (b : At A (sndTest t))
    (c : Local d A)
    (e : Deriv A n (putAll (copies d (v n)) p) (putAll (copies d (v n)) q)) (x) :
    putAll x p ≈β putAll x q := by
  have k := preserve (allUses f a b c) e ⟨_,.refl _,.inl (putFull .entire p)⟩
  exact (unroll d n p x).symm.trans ((k.inst _).trans (unroll d n q x))

theorem atWide (g : ∀ n, At A (wide d (v n))) : Local d A := by
  intro n p q u h
  clear h
  induction u with
  | base a => exact a.elim (fun e => g n e) (fun e => (g n e).symm)
  | more _ _ ih => exact ih.app (.refl _)

end FrontierResearch.Hierarchy.Saturation
