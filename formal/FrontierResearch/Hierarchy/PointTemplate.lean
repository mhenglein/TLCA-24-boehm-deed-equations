import FrontierResearch.Hierarchy.PointTerminal

/-! An equation template can be used if the marked version has a
normal representative in which the delay itself is only data. -/
namespace FrontierResearch.Hierarchy.Contexts
open T Rows Plotkin Trace Candidate Coupled Exposure Interpolate
local infixl:72 " ⬝ " => T.ap

def tripleEnv (a k p) := push p (push k (one a))
def quadEnv (a z p h) := push h (tripleEnv a z p)
def eval (t a k p) := sub (tripleEnv a k p) t
def call (z h) := lam (wk z ⬝ v 0 ⬝ (v 0 ⬝ wk h ⬝ v 0))

/-- Using a literal lambda for the tested slot detects any occurrence
as an operator. No redex may be contracted in this syntactic check. -/
def Passive (n i : Nat) (t : T) :=
  Scope n t ∧ Normal t ∧ Normal (sub (put i ident) t)

structure Template where
  body : T
  rep : T
  scope : Scope 3 body
  safe : Passive 4 0 rep
  proof : rep ≈β eval body (v 3) (call (v 2) (v 0)) (v 1)

def showAt (d : Template) (a z p h) := sub (quadEnv a z p h) d.rep
def Same (d e : Template) (a k p) := eval d.body a k p ≈β eval e.body a k p

variable {n i : Nat} {p q a b k l u t z h : T} {d e : Template}

theorem normalTransfer {σ τ : Env} (s : Scope n t) (g : Normal (sub σ t))
    (j : ∀ i, i < n → Normal (τ i) ∧ (Head (σ i) → Head (τ i))) : Normal (sub τ t) := by
  induction t generalizing n σ τ with
  | v i => exact (j i s).1
  | ap f a r m =>
    refine ⟨?_,r s.1 g.2.1 j,m s.2 g.2.2 j⟩
    cases f with
    | v i => exact (j i s.1).2 g.1
    | ap => simp [Head]
    | lam => exact (g.1 _ rfl).elim
  | lam b ih =>
    apply ih (σ:=ext σ) (τ:=ext τ) (n:=n+1) s g
    intro i e
    cases i with
    | zero => exact ⟨trivial,id⟩
    | succ i =>
      obtain ⟨c,f⟩ := j i (Nat.lt_of_succ_lt_succ e)
      refine ⟨renNormal c _,fun a => renHead (f ?_) _⟩
      rintro w r
      exact a (ren (up Nat.succ) w) (by simp [ext,r])

theorem Passive.valid {σ : Env} (s : Passive n i t)
    (j : ∀ m, m < n → Normal (σ m) ∧ (m ≠ i → Head (σ m))) :
    Normal (sub σ t) := by
  apply normalTransfer s.1 s.2.2
  intro m l
  refine ⟨(j _ l).1,fun h => (j _ l).2 ?_⟩
  rintro rfl
  exact h _ (by rw [put,if_pos rfl]; rfl)

theorem three {P : Nat → Prop} (a : P 0) (b : P 1) (c : P 2) :
    ∀ i, i < 3 → P i := by
  intro i x
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl <;> assumption

theorem four {P : Nat → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, i < 4 → P i := by
  intro i x
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> assumption

theorem evalSub (s : Scope 3 t) (σ a k p) :
    sub σ (eval t a k p) = eval t (sub σ a) (sub σ k) (sub σ p) := by
  rw [eval,subSub,eval]
  apply agree s
  apply three <;> rfl

theorem evalCongr (s : Scope 3 t) (x : a ≈β b) (y : k ≈β l) (z : p ≈β q) :
    eval t a k p ≈β eval t b l q := by
  apply subCongr s
  apply three
  · exact z
  · exact y
  · exact x

theorem subCall (σ z h) : sub σ (call z h) = call (sub σ z) (sub σ h) := by
  simp only [call,sub,throughWk]
  rfl

theorem showAtSub (d : Template) (σ a z p h) :
    sub σ (showAt d a z p h) = showAt d (sub σ a) (sub σ z) (sub σ p) (sub σ h) := by
  rw [showAt,subSub,showAt]
  apply agree d.safe.1
  apply four <;> rfl

theorem showAtValid (d : Template) (ua : Input n a) (uz : Input n z) (up : Input n p)
    (dh : Data n h) : Data n (showAt d a z p h) := by
  refine ⟨scopeSub d.safe.1 ?_,d.safe.valid ?_⟩
  · apply four
    · exact dh.1
    · exact up.1
    · exact uz.1
    · exact ua.1
  · apply four
    · exact ⟨dh.2,fun h => (h rfl).elim⟩
    · exact ⟨up.2.2,fun _ => up.2.1⟩
    · exact ⟨uz.2.2,fun _ => uz.2.1⟩
    · exact ⟨ua.2.2,fun _ => ua.2.1⟩

theorem realize (d : Template) (a z p h) :
    showAt d a z p h ≈β eval d.body a (call z h) p := by
  have g := d.proof.inst (quadEnv a z p h)
  rw [evalSub d.scope,subCall] at g
  exact g

theorem Passive.build (s : Passive 3 1 t) :
    Passive 4 0 (eval t (v 3) (call (v 2) (v 0)) (v 1)) := by
  refine ⟨?_,?_,?_⟩
  · apply scopeSub s.1
    apply three <;> simp [tripleEnv,push,one,call,wk]
  · apply s.valid
    apply three <;> simp [tripleEnv,push,one,call,wk,Head]
  · rw [evalSub s.1,subCall]
    apply s.valid
    apply three <;> simp [tripleEnv,push,one,call,wk,Head,put,ident]

def passiveTemplate (s : Passive 3 1 t) : Template :=
  ⟨t,_,s.1,s.build,.refl _⟩

theorem nameLift {m σ τ} (r : Colour.References) (s : Scope n t)
    (a : ∀ i, i < n → Colour.Read r m (σ i) (τ i)) :
    Colour.Read r m (sub σ t) (sub τ t) := by
  induction t generalizing m n σ τ with
  | v i => exact a i s
  | ap _ _ x y => exact .app (x s.1 a) (y s.2 a)
  | lam _ ih =>
    apply Colour.Read.abs
    apply ih (n:=n+1) (σ:=ext σ) (τ:=ext τ) s
    intro i h
    cases i with
    | zero => exact .name (Nat.zero_lt_succ _)
    | succ i =>
      exact (a i (Nat.lt_of_succ_lt_succ h)).rename (Layer.higherSucc _)
        (fun _ u => Nat.succ_lt_succ u)

theorem readEval (r : Colour.References) (d : Template) (ca : Closed a) :
    Colour.Read r 0 (eval d.body a (funPart r.h) (argPart r.a))
      (eval d.body a (eta (v 0)) (v 1)) := by
  apply nameLift r d.scope
  apply three
  · exact readArg r
  · have j := readBranch r
    rw [Layer.overTwo] at j
    exact j
  · exact .plain ca

def Free (d e : Template) (a) := Same d e a (eta (v 0)) (v 1)
def Diag (d e : Template) (a) := Same d e a (eta (v 0)) (v 0 ⬝ ident)

theorem separate (ca : Closed a) (bad : ¬ h ⬝ ident ≈β p)
    (s : Same d e a (funPart h) (argPart p)) : Free d e a :=
  let r : Colour.References := ⟨h,p,bad⟩
  (readEval r d ca).reflect (readEval r e ca) s

theorem sameCongr (d e : Template) (x : a ≈β b) (y : k ≈β l) (z : p ≈β q) :
    Same d e a k p ↔ Same d e b l q :=
  changeSides (evalCongr d.scope x y z) (evalCongr e.scope x y z)

theorem independent (ca : Closed a) (s : Free d e a) (h p) :
    Same d e a (funPart h) p := by
  have g := s.inst (push (funPart h) (one p))
  simp only [evalSub d.scope,evalSub e.scope,subEta,sub,fixed ca] at g
  exact (sameCongr d e (.refl a) (show eta (funPart h) ≈β funPart h from etaLam _) (.refl p)).mp g

theorem diagonal (ca : Closed a) (s : Diag d e a) (h p) (l : h ⬝ ident ≈β p) :
    Same d e a (funPart h) (argPart p) := by
  have g := s.inst (one (funPart h))
  simp only [evalSub d.scope,evalSub e.scope,subEta,sub,fixed ca,fixed DeedProbe.safeI.1] at g
  have f : funPart h ⬝ ident ≈β argPart p :=
    (funEval h).trans ((Conv.refl _).app (l.map wk (fun u => u.rename _)))
  exact (sameCongr d e (.refl a) (show eta (funPart h) ≈β funPart h from etaLam _) f).mp g

theorem exactTest (ca : Closed a) (law : Diag d e a) (non : ¬ Free d e a) (h p) :
    Same d e a (funPart h) (argPart p) ↔ h ⬝ ident ≈β p :=
  ⟨fun s => Classical.byContradiction fun bad => non (separate ca bad s),
    diagonal ca law h p⟩

end FrontierResearch.Hierarchy.Contexts
