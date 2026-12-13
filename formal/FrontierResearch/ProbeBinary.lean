import FrontierResearch.Control

/-! A singleton at the identity. The criterion is on the readings of
the probe, before any particular equation has been chosen. -/
namespace FrontierResearch.Probe
open T Rows Diagram Universal
local infixl:72 " ⬝ " => T.ap

def readings (s : T) (c : Env) : Env := fun i => s ⬝ c i

/-- The two rows have the same equality pattern on the specified syntax. -/
def Matches (good : T → Prop) (r d : Env) :=
  ∀ p q, good p → good q → (sub d p ≈β sub d q ↔ sub r p ≈β sub r q)

theorem answer {m c p q} (hc : Markers m c) (hp : Input m p) (hq : Input m q) (s) :
    Solves (normalized c p) (normalized c q) s ↔
      sub (readings s c) p ≈β sub (readings s c) q :=
  (codes hc hp hq s).symm.trans (encoded hp hq (a:=readings s c) (fun _ _ => .refl _))

/-- The diagonal fixes the true bit. One genuine failure fixes the false bit. -/
theorem singletonIff {n c good x s} (hc : Markers (n+1) c)
    (input : ∀ p, good p → Input (n+1) p)
    (fails : ∃ p q, good p ∧ good q ∧ ¬ Solves (wrap (n+1) p) (wrap (n+1) q) x) :
    Sufficient good (n+1) c x [s] ↔ Matches good (row n x) (readings s c) := by
  have change (p q) (u : good p) (w : good q) :=
    answer hc (input p u) (input q w) s
  constructor
  · intro h p q u w
    rw [← change p q u w,← originalRow]
    have yes (i j) (a : good i) (b : good j)
        (g : Solves (normalized c i) (normalized c j) s) :
        Solves (wrap (n+1) i) (wrap (n+1) j) x := by
      exact (h i i i j a a a b (by
        intro t ht
        obtain rfl := List.mem_singleton.mp ht
        exact iff_of_true (.refl _) g)).mp (.refl _)
    refine ⟨yes p q u w,fun g => Classical.byContradiction fun bad => ?_⟩
    obtain ⟨i,j,a,b,f⟩ := fails
    exact f ((h p q i j u w a b (by
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact iff_of_false bad (fun e => f (yes i j a b e)))).mp g)
  · intro h p q i j u w a b obs
    rw [originalRow,originalRow,← h p q u w,← h i j a b,← change p q u w,← change i j a b]
    exact obs s (by simp)

theorem wholeIff {n c s x} (hc : Markers (n+2) c) :
    Sufficient (CleanInput (n+2)) (n+2) c x [s] ↔
      Matches (CleanInput (n+2)) (row (n+1) x) (readings s c) := by
  obtain ⟨p,q,_,no⟩ := controls n x
  exact singletonIff hc (fun _ h => h.1) ⟨_,_,p,q,no⟩

theorem bodyIff {n c s x} (hc : Markers (n+2) c) :
    Sufficient (CleanBody (n+2)) (n+2) c x [s] ↔
      Matches (CleanBody (n+2)) (row (n+1) x) (readings s c) := by
  obtain ⟨p,q,_,no⟩ := controls n x
  exact singletonIff hc (fun _ h => h.1) ⟨_,_,p.body,q.body,no⟩

theorem wholeOfRoot {m p} (hp : CleanBody m p) (e : rootEta p = 0) :
    CleanInput m p := by
  refine ⟨hp.1,(countZero _).mp ?_⟩
  rw [countWrap e]
  exact (countZero _).mpr hp.2

theorem cleanApp {m p q} (hp : CleanBody m p) (hq : Scope m q)
    (nq : Normal q) (eq : EtaFree q) : CleanBody m (p ⬝ q) :=
  ⟨⟨⟨hp.1.1,hq⟩,by simp [Head],hp.1.2.1,hp.1.2.2,nq⟩,hp.2,eq⟩

def double (n : Nat) := v (n+1) ⬝ (v (n+1) ⬝ v 0)

theorem doubleAt (n) : sub (row (n+1) ident) (double n) ≈β v 0 := by
  have hi : Closed ident := by simp [Closed,ident]
  simp only [double,sub,first hi,tail (n:=n+1) (i:=0) (by omega)]
  exact (identity _).trans (identity _)

/-- Only the innermost prefix binder could introduce an eta redex.
Replace its final argument by a double application of the first slot. -/
theorem removeBoundary {n d}
    (h : Matches (CleanInput (n+2)) (row (n+1) ident) d) :
    Matches (CleanBody (n+2)) (row (n+1) ident) d := by
  let r := row (n+1) ident
  have hd : CleanInput (n+2) (double n) :=
    wholeOfRoot (by simp [double,CleanBody,Input,Neutral,Head]) rfl
  have hy := (controls n ident).1
  have orig : sub r (double n) ≈β sub r (v 0) := doubleAt n
  have obs := (h _ _ hd hy).mpr orig
  have replace (p) (hp : CleanBody (n+2) p) :
      ∃ u, CleanInput (n+2) u ∧ sub d u ≈β sub d p ∧ sub r u ≈β sub r p := by
    by_cases ends : ∃ f, p = f ⬝ v 0
    · obtain ⟨f,rfl⟩ := ends
      have hf : CleanBody (n+2) f := ⟨⟨hp.1.1.1,hp.1.2.2.1,hp.1.2.2.2.1⟩,hp.2.1⟩
      exact ⟨_,wholeOfRoot (cleanApp hf hd.1.1 hd.1.2.2 hd.body.2) rfl,
        (Conv.refl _).app obs,(Conv.refl _).app orig⟩
    · exact ⟨p,wholeOfRoot hp ((rootZero p).mpr (fun f e => ends ⟨_,e⟩)),.refl _,.refl _⟩
  intro p q hp hq
  obtain ⟨u,hu,a,b⟩ := replace p hp
  obtain ⟨w,hw,g,j⟩ := replace q hq
  exact (changeSides a g).symm.trans ((h u w hu hw).trans (changeSides b j))

theorem stripIff {n c s} (hc : Markers (n+2) c) :
    Sufficient (CleanInput (n+2)) (n+2) c ident [s] ↔
    Sufficient (CleanBody (n+2)) (n+2) c ident [s] :=
  ⟨fun h => (bodyIff hc).mpr (removeBoundary ((wholeIff hc).mp h)),restrict⟩

/-- A lambda literal can occur as an argument, never as the head of
a neutral body. No special equation for two such literals is required. -/
def Literal (m : Nat) (l : T) :=
  Scope m l ∧ Normal l ∧ EtaFree l ∧ ∃ t, l = lam t

/-- Interface for translating the action of a row. The carrier is
specified independently of the equations being tested. -/
structure Action (m : Nat) (r d : Env) (D : T → Prop) (F : T → T) : Prop where
  slot : ∀ i, i < m → F (r i) ≈β d i
  mul : ∀ t u, D t → D u → F (t ⬝ u) ≈β F t ⬝ F u
  right : ∀ t l, D t → Literal m l → F (t ⬝ sub r l) ≈β F t ⬝ sub d l

def Faithful (D : T → Prop) (F : T → T) :=
  ∀ t u, D t → D u → (F t ≈β F u ↔ t ≈β u)

/-- A head acts either on a previously constructed neutral value
or on a literal abstraction. -/
theorem Action.evaluate {m r d D F} (h : Action m r d D F)
    (mem : ∀ p, CleanBody m p → D (sub r p)) {p} (hp : CleanBody m p) :
    F (sub r p) ≈β sub d p := by
  induction p with
  | v i => exact h.slot i hp.1.1
  | lam _ => exact (hp.1.2.1 _ rfl).elim
  | ap f t ih it =>
    have hf : CleanBody m f := ⟨⟨hp.1.1.1,hp.1.2.2.1,hp.1.2.2.2.1⟩,hp.2.1⟩
    have dt := mem f hf
    rw [sub,sub]
    by_cases head : Head t
    · have ht : CleanBody m t := ⟨⟨hp.1.1.2,head,hp.1.2.2.2.2⟩,hp.2.2⟩
      exact (h.mul _ _ dt (mem t ht)).trans ((ih hf).app (it ht))
    · have l : ∃ u, t = lam u := Classical.byContradiction
        fun no => head fun u e => no ⟨u,e⟩
      exact (h.right _ _ dt ⟨hp.1.1.2,hp.1.2.2.2.2,hp.2.2,l⟩).trans
        ((ih hf).app (.refl _))

theorem Action.matches {m r d D F} (h : Action m r d D F) (faith : Faithful D F)
    (mem : ∀ p, CleanBody m p → D (sub r p)) :
    Matches (CleanBody m) r d := by
  intro p q hp hq
  exact (changeSides (h.evaluate mem hp) (h.evaluate mem hq)).symm.trans
    (faith _ _ (mem p hp) (mem q hq))

/-- Reify every term on the n tail variables by guarding both
children of each application with the first slot. -/
def present (n : Nat) (t : T) := v n ⬝ freeze n t
def induced (n : Nat) (d : Env) (t : T) := sub d (present n t)

theorem presentation {n t} (ht : Scope n t) :
    CleanBody (n+1) (present n t) ∧ sub (row n ident) (present n t) ≈β t := by
  have i : Closed ident := by simp [Closed,ident]
  obtain ⟨a,b⟩ := frozen (d:=n) (widen ht (Nat.le_succ n)) (Nat.lt_succ_self _)
  refine ⟨cleanApp (by simp [CleanBody,Input,Neutral,Head]) a b
    ((countZero _).mp (cleanFreeze n t)),?_⟩
  have e : row n ident n ≈β ident := (first i n).symm ▸ Conv.refl _
  have j := thaw e t
  rw [agree ht (s:=row n ident) (q:=v) (fun _ h => tail h _),subId] at j
  exact (e.app j).trans (identity _)

theorem inScope {n p} (hp : CleanBody (n+1) p) : Scope n (sub (row n ident) p) := by
  apply scopeSub hp.1.1
  intro i h
  by_cases e : i < n
  · rw [tail e]; exact e
  · rw [show i = n by omega,first (by simp [Closed,ident])]
    simp [ident]

/-- If every element of the carrier has a clean representative, the
probe readings of those representatives force the only possible map. -/
theorem byRepresentatives {m r d D} (rep : T → T)
    (ok : ∀ t, D t → CleanBody m (rep t) ∧ sub r (rep t) ≈β t)
    (mem : ∀ p, CleanBody m p → D (sub r p))
    (mul : ∀ t u, D t → D u → D (t ⬝ u))
    (right : ∀ t l, D t → Literal m l → D (t ⬝ sub r l)) :
    Matches (CleanBody m) r d ↔
      Action m r d D (fun t => sub d (rep t)) ∧
      Faithful D (fun t => sub d (rep t)) := by
  refine ⟨fun h => ?_,fun g => g.1.matches g.2 mem⟩
  have eval {p t} (hp : CleanBody m p) (ht : D t) (e : sub r p ≈β t) :
      sub d (rep t) ≈β sub d p :=
    (h _ _ (ok t ht).1 hp).mpr ((ok t ht).2.trans e.symm)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    have hv : CleanBody m (v i) := ⟨⟨hi,by simp [Head],trivial⟩,trivial⟩
    exact eval hv (mem _ hv) (.refl _)
  · intro t u ht hu
    obtain ⟨p,a⟩ := ok t ht
    obtain ⟨q,b⟩ := ok u hu
    exact eval (cleanApp p q.1.1 q.1.2.2 q.2) (mul _ _ ht hu) (a.app b)
  · intro t l ht hl
    obtain ⟨p,a⟩ := ok t ht
    exact eval (cleanApp p hl.1 hl.2.1 hl.2.2.1) (right _ _ ht hl) (a.app (.refl _))
  · intro t u ht hu
    exact (h _ _ (ok t ht).1 (ok u hu).1).trans
      (changeSides (ok t ht).2 (ok u hu).2)

/-- A single probe at I acts faithfully on the *entire* open term
algebra. The right-action test is only for abstraction arguments. -/
def IdentityTest (n : Nat) (d : Env) :=
  Action (n+1) (row n ident) d (Scope n) (induced n d) ∧
  Faithful (Scope n) (induced n d)

theorem identityTestIff {n d} :
    Matches (CleanBody (n+1)) (row n ident) d ↔ IdentityTest n d := by
  apply byRepresentatives (present n) (fun _ ht => presentation ht) (fun _ hp => inScope hp)
    (fun _ _ ht hu => ⟨ht,hu⟩)
  intro t l ht hl
  have p := (presentation ht).1
  exact ⟨ht,(inScope (cleanApp p hl.1 hl.2.1 hl.2.2.1)).2⟩

theorem identityCriterion {n c s} (hc : Markers (n+2) c) :
    Sufficient (CleanInput (n+2)) (n+2) c ident [s] ↔
      IdentityTest (n+1) (readings s c) :=
  (stripIff hc).trans ((bodyIff hc).trans identityTestIff)

theorem binaryCriterion {c s} (hc : Markers 2 c) :
    Sufficient (CleanInput 2) 2 c ident [s] ↔ IdentityTest 1 (readings s c) :=
  identityCriterion hc

theorem closedInduced {n c s t} (hc : Markers (n+1) c) (cl : Closed s) (ht : Scope n t) :
    Closed (induced n (readings s c) t) :=
  scopeSub (presentation ht).1.1.1 fun i h => ⟨cl,hc.closed i h⟩

/-- Uniqueness pointwise up to beta. Only preservation is needed. -/
theorem uniqueAction {n d F} (h : Action (n+1) (row n ident) d (Scope n) F)
    (pres : ∀ t u, Scope n t → Scope n u → t ≈β u → F t ≈β F u)
    {t} (ht : Scope n t) : F t ≈β induced n d t := by
  obtain ⟨p,e⟩ := presentation ht
  exact (pres _ _ ht (inScope p) e.symm).trans (h.evaluate (fun _ hp => inScope hp) p)

end FrontierResearch.Probe
