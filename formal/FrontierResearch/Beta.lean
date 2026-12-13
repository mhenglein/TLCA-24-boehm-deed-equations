import FrontierResearch.Syntax
namespace FrontierResearch
open T

/-- One round of parallel beta reduction, including an idle round. -/
inductive Par : T → T → Prop where
  | var (i) : Par (v i) (v i)
  | app : Par f g → Par a b → Par (ap f a) (ap g b)
  | abs : Par a b → Par (lam a) (lam b)
  | beta : Par p q → Par a b → Par (ap (lam p) a) (sub (one b) q)

theorem idle (t) : Par t t := by
  induction t <;> constructor <;> assumption

theorem Par.rename {p q} (h : Par p q) (r) : Par (ren r p) (ren r q) := by
  induction h generalizing r with
  | var => constructor
  | app _ _ f a => exact .app (f _) (a _)
  | abs _ b => exact .abs (b _)
  | beta _ _ b a => rw [← betaRen]; exact .beta (b _) (a _)

theorem Par.inst {p q} (h : Par p q) {s u : Env} (e : ∀ i, Par (s i) (u i)) :
    Par (sub s p) (sub u q) := by
  have lift : ∀ {s u : Env}, (∀ i, Par (s i) (u i)) → ∀ i, Par (ext s i) (ext u i) := by
    intro s u h i
    cases i with
    | zero => exact .var 0
    | succ i => exact (h i).rename _
  induction h generalizing s u with
  | var i => exact e i
  | app _ _ f a => exact .app (f e) (a e)
  | abs _ b => exact .abs (b (lift e))
  | beta _ _ b a => rw [← betaSub]; exact .beta (b (lift e)) (a e)

def dev : T → T
  | v i => v i
  | lam p => lam (dev p)
  | ap (lam b) a => sub (one (dev a)) (dev b)
  | ap f a => ap (dev f) (dev a)

theorem triangle {p q} (h : Par p q) : Par q (dev p) := by
  induction h with
  | var i => exact .var i
  | abs _ b => exact .abs b
  | @app f g a b h _ ih ia =>
    cases f with
    | v | ap => exact .app ih ia
    | lam p =>
      cases h
      cases ih with
      | abs j => exact .beta j ia
  | beta _ _ ih ia =>
    apply ih.inst
    intro i
    cases i with
    | zero => exact ia
    | succ i => exact .var i

inductive Run : Nat → T → T → Prop where
  | nil : Run 0 p p
  | step : Par p q → Run n q r → Run (n+1) p r

theorem strip {p q r n} (h : Par p q) (j : Run n p r) :
    ∃ t, Run n q t ∧ Par r t := by
  induction j generalizing q with
  | nil => exact ⟨_, .nil,h⟩
  | step a _ ih =>
    obtain ⟨_,b,c⟩ := ih (triangle a)
    exact ⟨_,.step (triangle h) b,c⟩

theorem grid {p q r n m} (h : Run m p q) (j : Run n p r) :
    ∃ t, Run n q t ∧ Run m r t := by
  induction h generalizing r with
  | nil => exact ⟨_,j,.nil⟩
  | step a _ ih =>
    obtain ⟨_,b,c⟩ := strip a j
    obtain ⟨_,d,e⟩ := ih b
    exact ⟨_,d,.step c e⟩

theorem Run.cat {p q r n m} (h : Run m p q) (j : Run n q r) : Run (n+m) p r := by
  induction h with
  | nil => exact j
  | step a _ ih => exact .step a (ih j)

theorem Run.map {p q n} (h : Run n p q) (f : T → T)
    (e : ∀ {a b}, Par a b → Par (f a) (f b)) : Run n (f p) (f q) := by
  induction h with
  | nil => exact .nil
  | step a _ ih => exact .step (e a) ih

theorem Run.inst {p q n} (h : Run n p q) (s : Env) : Run n (sub s p) (sub s q) :=
  h.map _ fun a => a.inst (fun _ => idle _)

def Join (m n : Nat) (p q : T) := ∃ t, Run m p t ∧ Run n q t
def Conv (p q : T) := ∃ m n, Join m n p q
infix:50 " ≈β " => Conv

theorem Conv.refl (p) : p ≈β p := ⟨0,0,p,.nil,.nil⟩
theorem Run.conv {n p q} (h : Run n p q) : p ≈β q := ⟨n,0,_,h,.nil⟩
theorem Par.conv {p q} (h : Par p q) : p ≈β q := (Run.step h .nil).conv
theorem Conv.symm {p q} : p ≈β q → q ≈β p
  | ⟨_,_,_,h,j⟩ => ⟨_,_,_,j,h⟩
theorem Conv.trans {p q r} (h : p ≈β q) (j : q ≈β r) : p ≈β r := by
  obtain ⟨_,_,_,a,b⟩ := h
  obtain ⟨_,_,_,c,d⟩ := j
  obtain ⟨_,e,f⟩ := grid b c
  exact ⟨_,_,_,a.cat e,d.cat f⟩

theorem Conv.map {p q} (h : p ≈β q) (f : T → T)
    (e : ∀ {a b}, Par a b → Par (f a) (f b)) : f p ≈β f q := by
  obtain ⟨_,_,_,a,b⟩ := h
  exact ⟨_,_,_,a.map f e,b.map f e⟩

theorem Conv.app {p q a b} (h : p ≈β q) (j : a ≈β b) : ap p a ≈β ap q b :=
  (h.map (ap · a) (fun k => .app k (idle _))).trans
    (j.map (ap q) (fun k => .app (idle _) k))

theorem Conv.abs {p q} (h : p ≈β q) : lam p ≈β lam q := h.map lam Par.abs
theorem Conv.inst {p q} (h : p ≈β q) (s : Env) : sub s p ≈β sub s q :=
  h.map _ (fun k => k.inst (fun _ => idle _))

/-- The usual least congruence containing beta. -/
inductive EqBeta : T → T → Prop where
  | refl : EqBeta p p
  | symm : EqBeta p q → EqBeta q p
  | trans : EqBeta p q → EqBeta q r → EqBeta p r
  | app : EqBeta p q → EqBeta a b → EqBeta (ap p a) (ap q b)
  | abs : EqBeta p q → EqBeta (lam p) (lam q)
  | beta : EqBeta (ap (lam b) a) (sub (one a) b)

theorem beta_iff {p q} : EqBeta p q ↔ p ≈β q := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | symm _ ih => exact ih.symm
    | trans _ _ a b => exact a.trans b
    | app _ _ a b => exact a.app b
    | abs _ a => exact a.abs
    | beta => exact (Par.beta (idle _) (idle _)).conv
  · have par : ∀ {x y}, Par x y → EqBeta x y := by
      intro x y h
      induction h with
      | var => exact .refl
      | app _ _ a b => exact .app a b
      | abs _ a => exact .abs a
      | beta _ _ a b => exact .trans (.app (.abs a) b) .beta
    have run : ∀ {k x y}, Run k x y → EqBeta x y := by
      intro k x y h
      induction h with
      | nil => exact .refl
      | step a _ ih => exact .trans (par a) ih
    rintro ⟨_,_,_,h,j⟩
    exact .trans (run h) (.symm (run j))

/-- Eta expansion of an actual abstraction is already a beta equality. -/
theorem openLambda (t : T) : ap (ren Nat.succ (lam t)) (v 0) ≈β t := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subRen]
  have e : (fun i => one (v 0) (up Nat.succ i)) = v := by
    funext i; cases i <;> rfl
  rw [e,subId]
  exact .refl _

end FrontierResearch
