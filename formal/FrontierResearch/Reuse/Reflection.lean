import FrontierResearch.Reuse.Rigidity

/-! A positive application returning to X is the only possible
obstruction once X cannot expose a lambda. -/
namespace FrontierResearch.Reuse
open T Rows Probe Diagram
local infixl:72 " ⬝ " => T.ap

def NoReturn (x : T) :=
  ∀ f a, Normal (f ⬝ a) → ¬ x ≈β sub (fun _ => x) (f ⬝ a)

theorem neutral {s : Env} (r : ∀ i, Rigid (s i)) {p} (a : Neutral p) :
    Rigid (sub s p) := by
  induction p with
  | v i => exact r i
  | lam t => exact (a.1 _ rfl).elim
  | ap _ _ ih _ => exact rigidApp (ih ⟨a.2.1,a.2.2.1⟩) _

theorem appVar {p a i} (r : Rigid p) : ¬ p ⬝ a ≈β v i := by
  rintro ⟨_,_,_,l,h⟩
  obtain ⟨_,_,rfl,_⟩ := Rows.peel r l
  have e : ∀ {k t}, Run k (v i) t → t = v i := by
    intro k t j
    induction k generalizing t with
    | zero => cases j; rfl
    | succ _ ih => cases j with | step e f => cases e; exact ih f
  cases e h

theorem rowRigid {x} (r : Rigid x) (d i) : Rigid (row d x i) := by
  induction d generalizing i with
  | zero => cases i with
    | zero => exact r
    | succ i => exact rigidVar i
  | succ d ih =>
    cases i with
    | zero => exact rigidVar _
    | succ i =>
      intro t e
      have h := e.inst (one ident)
      rw [show sub (one ident) (row (d+1) x (i+1)) = row d x i from Trace.dropWk ..] at h
      exact ih i _ h

theorem closedVar {x i} (hx : Closed x) (r : Rigid x) : ¬ x ≈β v i := by
  intro h
  have e := h.inst (fun _ => ident)
  rw [fixed hx] at e
  exact r _ e

theorem varEq {x d i j} (hx : Closed x) (r : Rigid x) (hi : i < d+1) (hj : j < d+1)
    (e : row d x i ≈β row d x j) : i = j := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with a|a <;>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with b|b
  · exact a.trans b.symm
  · rw [a,first hx,tail b] at e; exact (closedVar hx r e).elim
  · rw [b,first hx,tail a] at e; exact (closedVar hx r e.symm).elim
  · rw [tail a,tail b] at e; exact v.inj (uniqueNF trivial trivial e)

theorem noApp {x i d f a} (hx : Closed x) (r : Rigid x) (u : NoReturn x)
    (hi : i < d+1) (sc : Scope (d+1) (f ⬝ a)) (nf : Normal (f ⬝ a)) :
    ¬ row d x i ≈β sub (row d x) (f ⬝ a) := by
  intro e
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
  · rw [h,first hx] at e
    have l := e.inst (fun _ => x)
    rw [fixed hx,subSub] at l
    apply u f a nf
    apply l.trans
    apply subCongr sc
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with b|b
    · rw [b,first hx,fixed hx]; exact .refl _
    · rw [tail b]; exact .refl _
  · rw [tail h] at e
    exact appVar (neutral (rowRigid r d) ⟨nf.1,nf.2.1⟩) e.symm

theorem reflect {x d p q} (hx : Closed x) (r : Rigid x) (u : NoReturn x)
    (a : Scope (d+1) p) (b : Scope (d+1) q) (np : Normal p) (nq : Normal q)
    (e : sub (row d x) p ≈β sub (row d x) q) : p = q := by
  have rig {d t} (h : Head t) (n : Normal t) : Rigid (sub (row d x) t) :=
    neutral (rowRigid r _) ⟨h,n⟩
  induction p generalizing d q with
  | v i =>
    cases q with
    | v j => exact congrArg v (varEq hx r a b e)
    | lam t => exact (rowRigid r d i _ e).elim
    | ap f t => exact (noApp hx r u a b nq e).elim
  | lam p ih =>
    cases q with
    | v j => exact (rowRigid r d j _ e.symm).elim
    | ap f t => exact (rig (d:=d) (t:=f ⬝ t) (by simp [Head]) nq _ e.symm).elim
    | lam q => exact congrArg lam (ih (d:=d+1) a b np nq ((wrap_iff 1 _ _).mp e))
  | ap p t f g =>
    cases q with
    | v j => exact (noApp hx r u b a np e.symm).elim
    | lam q => exact (rig (d:=d) (t:=p ⬝ t) (by simp [Head]) np _ e).elim
    | ap q w =>
      have j := cancel (rig np.1 np.2.1) (rig nq.1 nq.2.1) e
      rw [f a.1 b.1 np.2.1 nq.2.1 j.1,g a.2 b.2 np.2.2 nq.2.2 j.2]

end FrontierResearch.Reuse
