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
The existence of P is an explicit premise, outside this check.

Write H z = P (Ω z). The two probes y and λu.y u agree under H for
every closed y, yet give distinct results for a free y. No η rule is used.
The final theorem binaryCounterexample compares two equations that have the
same nonempty closed solution set after encoding. Before encoding one has
exactly one solution modulo β and the other has no solutions.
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

theorem closedProbe {p} (same : ∀ z, Closed z → ap p z ≈β ap p ident)
    {b} (cb : Closed b) : ap p (ap loop b) ≈β ap p (ap loop (eta b)) := by
  have cl : Closed loop := by simp [Closed,loop,delta]
  have ce : Closed (eta b) :=
    ⟨scopeRen cb (by intros; omega), Nat.zero_lt_one⟩
  exact (same (ap loop b) ⟨cl, cb⟩).trans (same (ap loop (eta b)) ⟨cl, ce⟩).symm

theorem protectedProbes {p} (cp : Closed p)
    (same : ∀ z, Closed z → ap p z ≈β ap p ident)
    (diff : ¬ ap p (v 0) ≈β ap p ident) :
    (∀ b, Closed b → ap p (ap loop b) ≈β ap p (ap loop (eta b))) ∧
    ¬ ap p (ap loop (v 0)) ≈β ap p (ap loop (eta (v 0))) := by
  exact ⟨fun _ cb => closedProbe same cb, separate cp diff⟩

/-! ## The second argument controls cancellation -/

/-- No reduct exposes a lambda at the root. -/
def Blocked (b : T) := ∀ {n t}, Run n b t → Head t

theorem renConv {p q} (h : p ≈β q) (r) : ren r p ≈β ren r q :=
  h.map _ (fun j => j.rename r)

theorem splitHead (b : T) : Blocked b ∨ b ≈β eta b := by
  by_cases h : b ≈β eta b
  · exact .inr h
  left
  intro n t path u eq
  subst t
  have retract : eta (lam u) ≈β lam u := by
    have j := (Par.beta (idle (ren (up Nat.succ) u)) (idle (v 0))).conv
    have e : (fun i => one (v 0) (up Nat.succ i)) = v := by
      funext i
      cases i <;> rfl
    rw [subRen, e, subId] at j
    exact j.abs
  have k : eta b ≈β eta (lam u) :=
    ((renConv path.conv Nat.succ).app (.refl _)).abs
  exact h (path.conv.trans (k.trans retract).symm)

theorem peelBlocked {f a t n} (h : Blocked f) (r : Run n (ap f a) t) :
    ∃ g u, t = ap g u ∧ Run n f g ∧ Run n a u := by
  induction n generalizing f a with
  | zero => cases r; exact ⟨_,_,rfl,.nil,.nil⟩
  | succ n ih =>
    cases r with
    | step p q =>
      cases p with
      | beta => exact (h .nil _ rfl).elim
      | app l k =>
        obtain ⟨_,_,e,c,d⟩ := ih (fun j => h (.step l j)) q
        exact ⟨_,_,e,.step l c,.step k d⟩

theorem blockedApp {f} (h : Blocked f) (x) : Blocked (ap f x) := by
  intro n t j
  obtain ⟨_,_,rfl,_⟩ := peelBlocked h j
  intro y k
  contradiction

theorem cancel {f g a b} (hf : Blocked f) (hg : Blocked g) (e : ap f a ≈β ap g b) :
    f ≈β g ∧ a ≈β b := by
  obtain ⟨_,_,_,l,r⟩ := e
  obtain ⟨_,_,rfl,p,q⟩ := peelBlocked hf l
  obtain ⟨_,_,eq,r,s⟩ := peelBlocked hg r
  cases eq
  exact ⟨⟨_,_,_,p,r⟩,⟨_,_,_,q,s⟩⟩

theorem cancelTwo {f a b u v} (hf : Blocked f)
    (e : ap (ap f a) u ≈β ap (ap f b) v) : a ≈β b ∧ u ≈β v := by
  obtain ⟨h,k⟩ := cancel (blockedApp hf a) (blockedApp hf b) e
  exact ⟨(cancel hf hf h).2,k⟩

/-! ## Hide arbitrary computations in a normal form -/

/-- Insert variable d as the operator of every application.
    When d is assigned I this restores the original computation. -/
def prefixI (d : Nat) : T → T
  | v i => v i
  | lam body => lam (prefixI (d+1) body)
  | ap f x => ap (ap (v d) (prefixI d f)) (prefixI d x)

theorem prefixNormal (p d) : Normal (prefixI d p) := by
  induction p generalizing d <;> simp_all [prefixI,Head]

theorem prefixScope {p d} (h : Scope d p) : Scope (d+1) (prefixI d p) := by
  induction p generalizing d with
  | v i => exact Nat.lt_succ_of_lt h
  | lam _ ih => exact ih h
  | ap _ _ f a => exact ⟨⟨Nat.lt_succ_self _, f h.1⟩,a h.2⟩

theorem restore {s : Env} {d} (p) (e : s d ≈β ident) :
    sub s (prefixI d p) ≈β sub s p := by
  induction p generalizing d s with
  | v => exact .refl _
  | lam _ ih => exact (ih (d:=d+1) (s:=ext s) (renConv e Nat.succ)).abs
  | ap _ _ f a =>
    have r := (e.app (f e)).trans (Par.beta (idle (v 0)) (idle _)).conv
    exact r.app (a e)

def payload (p z : T) := ap (ap (v 1) (prefixI 1 p)) z
def guard (a u : T) := ap (ap (v 0) a) u
def lhs (p : T) := guard (v 1) (payload p (v 0))
def rhs (p : T) := guard ident (payload p (v 0))
def alt (p : T) := guard ident (payload p (eta (v 0)))

theorem valid {p} (cp : Closed p) :
    Input 2 (lhs p) ∧ Input 2 (rhs p) ∧ Input 2 (alt p) := by
  have sc : Scope 1 p := by
    simpa [fixedRen cp] using (scopeRen (r:=id) cp (m:=1) (by intros; omega))
  have a := prefixScope sc
  have b := prefixNormal p 1
  simp [lhs,rhs,alt,guard,payload,Input,Neutral,Head,eta,ident,a,b]

theorem evalPayload {p} {s : Env} (cp : Closed p) (e : s 1 ≈β ident) (z) :
    sub s (payload p z) ≈β ap p (sub s z) := by
  have r := (e.app (restore p e)).trans (Par.beta (idle (v 0)) (idle _)).conv
  rw [sub, one, fixed cp] at r
  exact r.app (.refl _)

/-- Once the second slot is closed, the two predicates agree for every
    first slot. The first slot is not even required to be closed. -/
theorem agreeAll {p} (cp : Closed p)
    (same : ∀ z, Closed z → ap p z ≈β ap p (eta z)) {s : Env} (cb : Closed (s 0)) :
    sub s (lhs p) ≈β sub s (rhs p) ↔ sub s (lhs p) ≈β sub s (alt p) := by
  rcases splitHead (s 0) with h|h
  · have eq (e : s 1 ≈β ident) :
        sub s (payload p (v 0)) ≈β sub s (payload p (eta (v 0))) := by
      exact (evalPayload cp e (v 0)).trans
        ((same (s 0) cb).trans (evalPayload cp e (eta (v 0))).symm)
    constructor
    · intro k
      have e : s 1 ≈β ident := (cancelTwo h k).1
      exact ((Conv.refl (s 0)).app e).app (eq e)
    · intro k
      have e : s 1 ≈β ident := (cancelTwo h k).1
      exact ((Conv.refl (s 0)).app e).app (.refl _)
  · have q : sub s (rhs p) ≈β sub s (alt p) :=
      (Conv.refl _).app ((Conv.refl _).app h)
    exact changeSides (.refl _) q

theorem blockedVariable (i) : Blocked (v i) := by
  intro n t j
  have a : ∀ {k u}, Run k (v i) u → u = v i := by
    intro k
    induction k with
    | zero => intro u r; cases r; rfl
    | succ k ih =>
      intro u r
      cases r with
      | step f g => cases f; exact ih g
  rw [a j]
  simp [Head]

/-- In the original equations b is free after stripping the one shared
    lambda. Cancellation forces x to be I. The second equation then fails
    the protected probe. The argument even allows open x. -/
theorem originalRows {p} (cp : Closed p) (diff : ¬ ap p (v 0) ≈β ap p (eta (v 0))) (x) :
    (Solves (wrap 2 (lhs p)) (wrap 2 (rhs p)) x ↔ x ≈β ident) ∧
    ¬ Solves (wrap 2 (lhs p)) (wrap 2 (alt p)) x := by
  have reg (q : T) : Solves (wrap 2 (lhs p)) (wrap 2 q) x ↔
      sub (row 1 x) (lhs p) ≈β sub (row 1 x) q :=
    (changeSides (residual 1 _ _) (residual 1 _ _)).trans (wrap_iff 1 _ _)
  rw [reg,reg]
  have hb : Blocked (row 1 x 0) := blockedVariable 0
  refine ⟨⟨?_,?_⟩, ?_⟩
  · intro h
    have eq : ren Nat.succ x ≈β ident := (cancelTwo hb h).1
    have j := eq.inst (one ident)
    rw [subRen, show (fun i => one ident (Nat.succ i)) = v by rfl, subId] at j
    exact j
  · intro e
    exact ((Conv.refl (v 0)).app (renConv e Nat.succ)).app (.refl _)
  · intro h
    obtain ⟨e,j⟩ := cancelTwo hb h
    exact diff ((evalPayload cp (s:=row 1 x) e (v 0)).symm.trans
      (j.trans (evalPayload cp e (eta (v 0)))))

/-- All marker families of arity two work. No decoding assumption is needed.
    Apply both equations to the same S and inspect its second output. -/
theorem agreeEncoded {p} (cp : Closed p)
    (same : ∀ z, Closed z → ap p z ≈β ap p (eta z))
    {c : Env} (hc : Markers 2 c) {s} (cs : Closed s) :
    Solves (code 2 c (wrap 2 (lhs p))) (code 2 c (wrap 2 (rhs p))) s ↔
    Solves (code 2 c (wrap 2 (lhs p))) (code 2 c (wrap 2 (alt p))) s := by
  let a : Env := fun i => ap s (c i)
  have reads : Reads 2 c s a := fun _ _ => .refl _
  have h : Closed (a 0) := ⟨cs, hc.closed 0 (by decide)⟩
  obtain ⟨l,r,t⟩ := valid cp
  exact (changeSides (readBody l.1 reads) (readBody r.1 reads)).trans
    ((agreeAll cp same (s:=a) h).trans
      (changeSides (readBody l.1 reads) (readBody t.1 reads)).symm)

/-- The normal deeds from C002 have the same solutions as the raw code. -/
theorem normalizedIff {t u c} (ht : Input 2 t) (hu : Input 2 u)
    (hc : Markers 2 c) (s) :
    Solves (normalized c t) (normalized c u) s ↔
    Solves (code 2 c (wrap 2 t)) (code 2 c (wrap 2 u)) s :=
  (changeSides ((normalize ht hc).1.app (.refl _)) ((normalize hu hc).1.app (.refl _))).symm

/-- The same three normal inputs work for all binary marker families.
    The closed solutions of the two deed equations coincide and contain
    λz.I. One original equation has exactly the β-class of I as solutions.
    The other has none, even allowing open terms. -/
def BinarySeparation : Prop :=
    ∃ l r t, Input 2 l ∧ Input 2 r ∧ Input 2 t ∧
      (∀ c, Markers 2 c →
        Deed (normalized c l) ∧ Deed (normalized c r) ∧ Deed (normalized c t) ∧
        Closed constI ∧ Solves (normalized c l) (normalized c r) constI ∧
        ∀ s, Closed s →
          (Solves (normalized c l) (normalized c r) s ↔
           Solves (normalized c l) (normalized c t) s)) ∧
      Closed ident ∧ Solves (wrap 2 l) (wrap 2 r) ident ∧
      (∀ x, Solves (wrap 2 l) (wrap 2 r) x ↔ x ≈β ident) ∧
      (∀ x, ¬ Solves (wrap 2 l) (wrap 2 t) x)

/-- This is exactly the interface provided by an eta-sensitive probe.
    The probe itself can be constructed independently. -/
theorem binaryFromProbe {p} (cp : Closed p)
    (same : ∀ z, Closed z → ap p z ≈β ap p (eta z))
    (diff : ¬ ap p (v 0) ≈β ap p (eta (v 0))) : BinarySeparation := by
  obtain ⟨a,b,d⟩ := valid cp
  have h := originalRows cp diff
  have hit := (h ident).1.mpr (.refl _)
  refine ⟨lhs p,rhs p,alt p,a,b,d,?_,Nat.zero_lt_one,hit,fun x => (h x).1,fun x => (h x).2⟩
  intro c hc
  refine ⟨(normalize a hc).2,(normalize b hc).2,(normalize d hc).2,
    (by simp [Closed,constI,ident]),?_,?_⟩
  · apply (normalizedIff a b hc constI).mpr
    exact necessary (n:=1) (c:=c) hit (Par.beta (idle ident) (idle _)).conv
  · intro s cs
    exact (normalizedIff a b hc s).trans
      ((agreeEncoded cp same hc cs).trans (normalizedIff a d hc s).symm)

/-- Convert the published Plotkin premise into the required probe. -/
theorem binaryCounterexample {p} (cp : Closed p)
    (same : ∀ z, Closed z → ap p z ≈β ap p ident)
    (diff : ¬ ap p (v 0) ≈β ap p ident) : BinarySeparation := by
  let h := lam (ap p (ap loop (v 0)))
  have cl : Closed loop := by simp [Closed,loop,delta]
  have ch : Closed h := by
    have g : Scope 1 p := by
      simpa [fixedRen cp] using (scopeRen (r:=id) cp (m:=1) (by intros; omega))
    exact ⟨g, (by simp [loop,delta]), Nat.zero_lt_one⟩
  have eval (z) : ap h z ≈β ap p (ap loop z) := by
    have j := (Par.beta (idle (ap p (ap loop (v 0)))) (idle z)).conv
    rw [sub, fixed cp, sub, fixed cl, sub, one] at j
    exact j
  obtain ⟨hit, miss⟩ := protectedProbes cp same diff
  apply binaryFromProbe ch
  · intro z cz
    exact (changeSides (eval z) (eval (eta z))).mpr (hit z cz)
  · exact fun j => miss ((changeSides (eval _) (eval _)).mp j)

end ProtectedArgument

#print axioms ProtectedArgument.protectedProbes
#print axioms ProtectedArgument.binaryFromProbe
#print axioms ProtectedArgument.binaryCounterexample
#print ProtectedArgument.BinarySeparation
#check ProtectedArgument.binaryFromProbe
#check ProtectedArgument.binaryCounterexample
