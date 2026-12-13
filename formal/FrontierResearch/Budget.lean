import FrontierResearch.Beta

/-! Count only rounds that need unrestricted contraction. The narrow rule
is stable under substitution, which lets a free path cross a counted one. -/
namespace FrontierResearch.Budget
open T

inductive Simple : T → Prop where
  | many : Simple (lam (lam p))
  | send : Simple (lam (ap (v 0) p))
  | unit : Simple (lam (v 0))

theorem Simple.subst {p} (h : Simple p) (s) : Simple (sub s p) := by
  cases h with
  | many => exact .many
  | send => exact .send
  | unit => exact .unit

theorem Simple.reduce {p q} (h : Simple p) (j : Par p q) : Simple q := by
  cases h with
  | many => cases j with | abs i => cases i; exact .many
  | unit => cases j with | abs i => cases i; exact .unit
  | send =>
    cases j with
    | abs i => cases i with | app f _ => cases f; exact .send

def Allowed (wide : Bool) (f a : T) := wide = true ∨ Simple f ∨ Simple a

theorem Allowed.subst {w f a} (h : Allowed w f a) (s) : Allowed w (sub s f) (sub s a) :=
  h.imp_right fun g => g.imp (·.subst s) (·.subst s)

theorem Allowed.reduce {w f a g b} (h : Allowed w f a) (i : Par f g) (j : Par a b) :
    Allowed w g b :=
  h.imp_right fun k => k.imp (·.reduce i) (·.reduce j)

inductive Step (wide : Bool) : T → T → Prop where
  | var (i) : Step wide (v i) (v i)
  | app : Step wide f g → Step wide a b → Step wide (ap f a) (ap g b)
  | abs : Step wide p q → Step wide (lam p) (lam q)
  | beta : Allowed wide (lam p) a → Step wide p q → Step wide a b →
      Step wide (ap (lam p) a) (sub (one b) q)

theorem stay (w t) : Step w t t := by
  induction t <;> constructor <;> assumption

theorem Step.par {w p q} (h : Step w p q) : Par p q := by
  induction h with
  | var => exact .var _
  | app _ _ f a => exact .app f a
  | abs _ b => exact .abs b
  | beta _ _ _ b a => exact .beta b a

theorem unrestricted {p q} (h : Par p q) : Step true p q := by
  induction h with
  | var => exact .var _
  | app _ _ f a => exact .app f a
  | abs _ b => exact .abs b
  | beta _ _ b a => exact .beta (.inl rfl) b a

theorem Step.rename {w p q} (h : Step w p q) (r) : Step w (ren r p) (ren r q) := by
  induction h generalizing r with
  | var => exact .var _
  | app _ _ f a => exact .app (f _) (a _)
  | abs _ b => exact .abs (b _)
  | beta e _ _ b a =>
    have keep {t} (g : Simple t) : Simple (ren r t) := by
      cases g with
      | unit => exact .unit
      | many => exact .many
      | send => exact .send
    rw [← betaRen]
    exact .beta (e.imp_right fun k => k.imp keep keep) (b _) (a _)

theorem Step.inst {w p q} (h : Step w p q) {s u : Env} (e : ∀ i, Step w (s i) (u i)) :
    Step w (sub s p) (sub u q) := by
  have lift {s u : Env} (a : ∀ i, Step w (s i) (u i)) (i) :
      Step w (ext s i) (ext u i) := by
    cases i with
    | zero => exact .var _
    | succ i => exact (a i).rename _
  induction h generalizing s u with
  | var i => exact e i
  | app _ _ f a => exact .app (f e) (a e)
  | abs _ b => exact .abs (b (lift e))
  | beta j _ _ b a =>
    rw [← betaSub]
    exact .beta (j.subst s) (b (lift e)) (a e)

theorem Step.one {w p q a b} (h : Step w p q) (i : Step w a b) :
    Step w (sub (FrontierResearch.one a) p) (sub (FrontierResearch.one b) q) := by
  apply h.inst
  intro j
  cases j with
  | zero => exact i
  | succ => exact .var _

/-- The two outgoing steps exchange their widths. They do not both
need the larger allowance. -/
theorem diamond {c d p q r} (h : Step c p q) (j : Step d p r) :
    ∃ t, Step d q t ∧ Step c r t := by
  induction h generalizing r with
  | var => cases j; exact ⟨_,.var _,.var _⟩
  | abs _ ih =>
    cases j with
    | abs b =>
      obtain ⟨_,l,u⟩ := ih b
      exact ⟨_,.abs l,.abs u⟩
  | app g x f a =>
    cases j with
    | app i k =>
      obtain ⟨_,l,u⟩ := f i
      obtain ⟨_,m,t⟩ := a k
      exact ⟨_,.app l m,.app u t⟩
    | beta e i k =>
      obtain ⟨_,l,u⟩ := f (.abs i)
      obtain ⟨_,m,t⟩ := a k
      have ok := e.reduce g.par x.par
      cases g
      cases l with
      | abs y =>
        cases u with
        | abs z => exact ⟨_,.beta ok y m,z.one t⟩
  | beta e i k f a =>
    cases j with
    | app g x =>
      cases g with
      | abs l =>
        obtain ⟨_,u,y⟩ := f l
        obtain ⟨_,m,t⟩ := a x
        exact ⟨_,u.one m,.beta (e.reduce (.abs l.par) x.par) y t⟩
    | beta _ l j =>
      obtain ⟨_,u,y⟩ := f l
      obtain ⟨_,m,t⟩ := a j
      exact ⟨_,u.one m,y.one t⟩

def fee (wide : Bool) := if wide then 1 else 0

inductive Path : Nat → T → T → Prop where
  | nil : Path 0 p p
  | step : Step w p q → Path n q r → Path (n + fee w) p r

theorem Step.path {w p q} (h : Step w p q) : Path (fee w) p q := by
  simpa only [Nat.zero_add] using Path.step h .nil

theorem Path.chain {m n p q t} (h : Path m p q) (j : Path n q t) :
    Path (n+m) p t := by
  induction h with
  | nil => exact j
  | step a _ ih =>
    rw [← Nat.add_assoc]
    exact .step a (ih j)

theorem across {w n p q r} (h : Step w p q) (j : Path n p r) :
    ∃ t, Path n q t ∧ Step w r t := by
  induction j generalizing q with
  | nil => exact ⟨_,.nil,h⟩
  | step i _ ih =>
    obtain ⟨_,a,b⟩ := diamond h i
    obtain ⟨_,m,t⟩ := ih b
    exact ⟨_,.step a m,t⟩

theorem commute {m n p q r} (h : Path m p q) (j : Path n p r) :
    ∃ t, Path n q t ∧ Path m r t := by
  induction h generalizing r with
  | nil => exact ⟨_,j,.nil⟩
  | step i _ ih =>
    obtain ⟨_,a,b⟩ := across i j
    obtain ⟨_,l,t⟩ := ih a
    exact ⟨_,l,.step b t⟩

theorem Path.conv {n p q} (h : Path n p q) : p ≈β q := by
  induction h with
  | nil => exact .refl _
  | step a _ ih => exact a.par.conv.trans ih

theorem count {n p q} (h : Run n p q) : Path n p q := by
  induction h with
  | nil => exact .nil
  | step a _ ih => exact .step (unrestricted a) ih

def Meet (m n : Nat) (p q : T) := ∃ t, Path m p t ∧ Path n q t

theorem ordinary {p q} : p ≈β q ↔ ∃ m n, Meet m n p q := by
  constructor
  · rintro ⟨m,n,t,a,b⟩
    exact ⟨m,n,t,count a,count b⟩
  · rintro ⟨_,_,_,a,b⟩
    exact a.conv.trans b.conv.symm

theorem Meet.symm {m n p q} (h : Meet m n p q) : Meet n m q p :=
  let ⟨_,l,r⟩ := h
  ⟨_,r,l⟩

theorem Meet.trans {m n a b p q r} (h : Meet m n p q) (j : Meet a b q r) :
    Meet (a+m) (n+b) p r := by
  obtain ⟨_,u,w⟩ := h
  obtain ⟨_,l,g⟩ := j
  obtain ⟨_,x,y⟩ := commute w l
  exact ⟨_,u.chain x,g.chain y⟩

theorem Meet.left {m n p q r} (h : Meet m n p q) (a : Path 0 p r) :
    Meet m n r q := by
  obtain ⟨_,u,w⟩ := h
  obtain ⟨_,x,y⟩ := commute a u
  exact ⟨_,x,by simpa using w.chain y⟩

theorem Path.lift {m p q} (h : Path m p q) (f : T → T)
    (g : ∀ {w p q}, Step w p q → Step w (f p) (f q)) : Path m (f p) (f q) := by
  induction h with
  | nil => exact .nil
  | step a _ ih => exact .step (g a) ih

theorem Path.app {m p q} (h : Path m p q) (u) : Path m (ap p u) (ap q u) :=
  h.lift _ (fun a => .app a (stay _ _))

theorem Path.arg {m p q} (h : Path m p q) (u) : Path m (ap u p) (ap u q) :=
  h.lift _ (fun a => .app (stay _ _) a)

theorem Path.abs {m p q} (h : Path m p q) : Path m (lam p) (lam q) :=
  h.lift lam Step.abs

theorem Path.inst {m p q} (h : Path m p q) (s : Env) : Path m (sub s p) (sub s q) :=
  h.lift (sub s) (fun a => a.inst (fun _ => stay _ _))

theorem freeBeta {b a} (h : Simple (lam b) ∨ Simple a) :
    Path 0 (ap (lam b) a) (sub (one a) b) :=
  (Step.beta (wide:=false) (.inr h) (stay _ _) (stay _ _)).path

/-- The number of original parallel rounds stays fixed when a path of
preliminary calculations moves from the source to the target. -/
theorem crossRun {m n p q r} (h : Run n p q) (j : Path m p r) :
    ∃ t, Run n r t ∧ Path m q t := by
  induction h generalizing r with
  | nil => exact ⟨_,.nil,j⟩
  | step a _ ih =>
    obtain ⟨_,u,w⟩ := across (unrestricted a) j
    obtain ⟨_,l,g⟩ := ih u
    exact ⟨_,.step w.par l,g⟩

def Completes (P : T → Prop) :=
  ∀ {t u}, P t → Par t u → ∃ v, Path 0 u v ∧ P v

def Kept (P : T → Prop) :=
  ∀ {t u}, P t → Step false t u → P u

theorem completeRun {P : T → Prop} (e : Completes P) {n t u}
    (h : Run n t u) (i : P t) : ∃ v, Path 0 u v ∧ P v := by
  induction n generalizing t u with
  | zero => cases h; exact ⟨_,.nil,i⟩
  | succ n ih =>
    cases h with
    | step a b =>
      obtain ⟨_,r,j⟩ := e i a
      obtain ⟨_,s,k⟩ := crossRun b r
      obtain ⟨_,g,l⟩ := ih s j
      exact ⟨_,k.chain g,l⟩

theorem keptPath {P : T → Prop} (e : Kept P) {t u}
    (h : Path 0 t u) (i : P t) : P u := by
  generalize eq : 0 = n at h
  induction h with
  | nil => exact i
  | @step w _ _ _ _ a b ih =>
    cases w with
    | true => contradiction
    | false => exact ih (e i a) eq

/-- Two disjoint syntactic invariants separate beta classes if both
are closed under free steps and recoverable for free after any parallel step. -/
theorem projectEqual {P Q : T → Prop} (e : Completes P) (f : Completes Q)
    (a : Kept P) (b : Kept Q) {p q} (i : P p) (j : Q q) (h : p ≈β q) :
    ∃ r, P r ∧ Q r := by
  obtain ⟨_,_,_,u,w⟩ := h
  obtain ⟨_,l,m⟩ := completeRun e u i
  obtain ⟨_,g,t⟩ := completeRun f w j
  obtain ⟨_,x,y⟩ := commute l g
  exact ⟨_,keptPath a x m,keptPath b y t⟩

end FrontierResearch.Budget
