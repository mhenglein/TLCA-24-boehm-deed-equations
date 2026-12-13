import FrontierResearch.Uniform
import FrontierResearch.Limits

/-!
# Protecting the free argument of a Plotkin term

A local check against TLCA 24, commit 3e4098c2ecb5a263eb34ce693a5c4a28e865b005.
Use Lean 4.33.1, with the repository's formal library built.
Run `lake env lean ../standalone/A003Guard.lean` from formal/.

The external input is a closed P that is constant on closed arguments but
differs from that constant at a free variable. This is the Plotkin term
described on p. 19 of Manzonetto, Polonsky, Saurin and Simonsen.
The theorem below is conditional. It does not postulate P as an axiom.

Write H z = P (Ω z). The two probes y and λu.y u agree under H for
every closed y, yet give distinct results for a free y. No η rule is used.
-/

open FrontierResearch FrontierResearch.T
namespace ProtectedArgument

/-- At depth d, only the free variables are replaced. -/
def mark (expanded : Bool) (d : Nat) : Env := fun i =>
  if i < d then v i else
  ap loop (if expanded then lam (ap (v (i+1)) (v 0)) else v i)

theorem underBinder (e d) : ext (mark e d) = mark e (d+1) := by
  funext i
  cases i with
  | zero => simp [ext, mark]
  | succ i =>
    by_cases h : i < d <;> cases e <;>
      simp [ext, mark, h, loop, delta, up]

theorem opaqueMark (e d) : Inert (mark e d) := by
  intro i
  unfold mark
  split
  · exact ⟨by simp, by intro u h; cases h; rfl⟩
  refine ⟨by simp, ?_⟩
  intro u h
  cases h with
  | app l r =>
    rw [loopStill l]
    cases e <;> simp only [Bool.false_eq_true, ↓reduceIte] at r ⊢
    · cases r; rfl
    · cases r with
      | abs a => cases a with
        | app f x => cases f; cases x; rfl

/-- No reduction can cross into a substituted mark. -/
theorem liftStep {p u e d} (h : Par (sub (mark e d) p) u) :
    ∃ t, Par p t ∧ sub (mark e d) t = u := by
  induction p generalizing d u with
  | v i => exact ⟨_, .var i, ((opaqueMark e d i).2 _ h).symm⟩
  | lam b ih =>
    cases h with
    | abs a =>
      rw [underBinder] at a
      obtain ⟨_,j,rfl⟩ := ih a
      exact ⟨_, .abs j, by rw [sub, underBinder]⟩
  | ap f a ih ia =>
    simp only [sub] at h
    generalize eq : sub (mark e d) f = g at h
    cases h with
    | app j l =>
      rw [← eq] at j
      obtain ⟨_,b,rfl⟩ := ih j
      obtain ⟨_,c,rfl⟩ := ia l
      exact ⟨_,.app b c,rfl⟩
    | beta j l =>
      cases f with
      | v i => exact ((opaqueMark e d i).1 _ eq).elim
      | ap => contradiction
      | lam b =>
        obtain ⟨_,c,rfl⟩ := ia l
        rw [← lam.inj eq] at j
        obtain ⟨_,t,E⟩ := ih (.abs j)
        cases t with
        | abs g =>
          rw [← lam.inj E]
          exact ⟨_, .beta g c, (betaSub _ _ _).symm⟩

theorem liftPath {p u e d n} (h : Run n (sub (mark e d) p) u) :
    ∃ t, Run n p t ∧ sub (mark e d) t = u := by
  induction n generalizing p with
  | zero => cases h; exact ⟨_, .nil, rfl⟩
  | succ n ih =>
    cases h with
    | step a s =>
      obtain ⟨_,b,rfl⟩ := liftStep a
      obtain ⟨_,c,r⟩ := ih s
      exact ⟨_, .step b c, r⟩

/-- A variable directly to the right of an application must be bound. -/
def rightOK (d : Nat) : T → Prop
  | v i => i < d
  | _ => True

def safe (d : Nat) : T → Prop
  | v _ => True
  | ap f a => safe d f ∧ safe d a ∧ rightOK d a
  | lam a => safe (d+1) a

theorem rightMark (e d p) : rightOK d (sub (mark e d) p) := by
  cases p with
  | v i => by_cases h : i < d <;> simp [sub,mark,h,rightOK]
  | ap | lam => trivial

theorem expandedSafe (d p) : safe d (sub (mark true d) p) := by
  induction p generalizing d with
  | v i =>
    by_cases h : i < d <;> simp [mark,h,safe,loop,delta,rightOK]
  | lam b ih => rw [sub,underBinder]; exact ih _
  | ap f a ih ia => exact ⟨ih _, ia _, rightMark _ _ _⟩

theorem bareSafe {d p} (h : safe d (sub (mark false d) p)) : Scope d p := by
  induction p generalizing d with
  | v i =>
    by_cases g : i < d
    · exact g
    · simp [mark,g,safe,rightOK] at h
  | lam b ih =>
    rw [sub,underBinder] at h
    exact ih h
  | ap _ _ ih ia => exact ⟨ih h.1, ia h.2.1⟩

def eta (b : T) := lam (ap (ren Nat.succ b) (v 0))

/-- If the protected probes joined, the unmarked P y would have a closed
    reduct. Substituting I in that reduction gives the same reduct. -/
theorem separate {p} (cp : Closed p) (diff : ¬ ap p (v 0) ≈β ap p ident) :
    ¬ ap p (ap loop (v 0)) ≈β ap p (ap loop (eta (v 0))) := by
  have m (e : Bool) : sub (mark e 0) (ap p (v 0)) = ap p (mark e 0 0) := by
    rw [sub, fixed cp, sub]
  change ¬ ap p (mark false 0 0) ≈β ap p (mark true 0 0)
  rw [← m false, ← m true]
  rintro ⟨_, _, _, l, r⟩
  obtain ⟨s, ls, h⟩ := liftPath l
  obtain ⟨t, _, k⟩ := liftPath r
  have cs : Closed s := bareSafe (d := 0) (by rw [h, ← k]; exact expandedSafe _ _)
  have j := ls.inst (one ident)
  rw [sub, fixed cp, sub, fixed cs] at j
  exact diff (ls.conv.trans j.conv.symm)

theorem protectedProbes {p} (cp : Closed p)
    (same : ∀ z, Closed z → ap p z ≈β ap p ident)
    (diff : ¬ ap p (v 0) ≈β ap p ident) :
    (∀ b, Closed b → ap p (ap loop b) ≈β ap p (ap loop (eta b))) ∧
    ¬ ap p (ap loop (v 0)) ≈β ap p (ap loop (eta (v 0))) := by
  refine ⟨?_, separate cp diff⟩
  intro b cb
  have cl : Closed loop := by simp [Closed,loop,delta]
  have ce : Closed (eta b) := by
    unfold eta
    exact ⟨scopeRen cb (by intros; omega), Nat.zero_lt_one⟩
  exact (same (ap loop b) ⟨cl, cb⟩).trans (same (ap loop (eta b)) ⟨cl, ce⟩).symm

end ProtectedArgument
#print axioms ProtectedArgument.protectedProbes
#check ProtectedArgument.protectedProbes
