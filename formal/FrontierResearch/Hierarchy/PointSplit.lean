import FrontierResearch.Hierarchy.PointRoute

/-! Split uses with a first argument whose head is bound by that
argument's own prefix. All other uses keep a common head, with
one η-expansion at bare occurrences. Equality throughout is β. -/
namespace FrontierResearch.Hierarchy.Fork
open T Trace Plotkin Interpolate Contexts Terminal Candidate
local infixl:72 " ⬝ " => T.ap

def initial : Cast
  | 0 => .target
  | _+1 => .name 3

def original (x t) := useTwo t (v 0) x
def divided (x t) := sub (after x) (route 0 initial t)

def Splits (x) := ∀ t r, Scope 2 t → Scope 2 r → Normal t → Normal r →
  original x t ≈β original x r → divided x t ≈β divided x r

variable {n m k : Nat} {p q t r s x : T} {ρ : Cast} {σ τ : Env}

theorem start (a : Normal t) (g : ht t < k) :
    ∃ p, Render 0 (sub (assigned 0 k initial) t) p (route 0 initial t) := by
  have h : Fits 0 initial := by
    intro i
    cases i <;> simp [initial,Role.valid,Ordinary]
  have w : Clear initial := by intro i; cases i <;> simp [initial]
  obtain ⟨p,q,b,y,_⟩ := (build h a g).1
  exact ⟨p,by rw [← y w]; exact b⟩

theorem inserted (cx : Closed x) (ct : Scope 2 t) (k : Nat) :
    sub (before x) (sub (assigned 0 k initial) t) =
      sub (one (sub (before x) (proxy 0 k))) (original x t) := by
  rw [subSub,original,twoSub ct,fixed cx,useTwo]
  apply agree ct
  intro i hi
  match i with
  | 0 => rfl
  | 1 =>
    change wk x = x
    exact fixedRen cx _
  | _+2 => omega

theorem split (cx : Closed x) (h : Simple x) : Splits x := by
  intro t r a b g j e
  let k := max (ht t) (ht r) + 1
  obtain ⟨_,l⟩ := start (k:=k) g (by omega)
  obtain ⟨_,z⟩ := start (k:=k) j (by omega)
  apply transfer x cx h l z
  rw [inserted cx a,inserted cx b]
  exact e.inst _

theorem necessary {c} (hc : Markers (n+2) c) (cx : Closed x)
    (g : Point Closed (n+2) c x) : Splits x :=
  split cx ((simpleIff cx).mp (twoTests hc cx g))

/-- Three kinds of images needed for the converse. No image is
a bare occurrence of the target variable. -/
inductive Piece (n : Nat) (ρ : Cast) : T → T → Prop where
  | name {i j} : ρ i = .name j → Piece n ρ (v i) (v j)
  | marker {i} : ρ i = .target → Piece n ρ (eta (v i)) (eta (v n))
  | test {i} : ρ i = .target → Piece n ρ (v i ⬝ ident) (v (n+1) ⬝ ident)

theorem Piece.up (a : Piece n ρ p q) : Piece (n+1) (castUp ρ) (wk p) (wk q) := by
  cases a with
  | name e => exact .name (by simp [castUp,e,Role.shift])
  | marker e => exact .marker (by simp [castUp,e,Role.shift])
  | test e => exact .test (by simp [castUp,e,Role.shift])

theorem Piece.evaluate (a : Piece n ρ p q) :
    route n ρ p = q ∧ bare ρ p = false := by
  cases a with
  | name e => simp [route,bare,e,Role.orig]
  | marker e => simp [route,bare,e,Role.orig,eta,wk,castUp,Role.shift,selected,choice]
  | test e =>
    simp [route,bare,e,Role.orig,castUp,selected,choice,ident,castPad]

theorem follows (h : Scope m t) (a : ∀ i, i < m → Piece n ρ (σ i) (τ i)) :
    route n ρ (sub σ t) = sub τ t ∧ bare ρ (sub σ t) = false := by
  induction t generalizing m n σ τ ρ with
  | v i => exact (a i h).evaluate
  | ap _ _ l r =>
    refine ⟨?_,rfl⟩
    simp only [sub,route,(l h.1 a).1,(l h.1 a).2,(r h.2 a).1,Bool.false_eq_true,if_false]
  | lam t ih =>
    have y : ∀ i, i < m+1 → Piece (n+1) (castUp ρ) (ext σ i) (ext τ i) := by
      intro i j
      cases i with
      | zero => exact .name rfl
      | succ i => exact (a i (by omega)).up
    exact ⟨congrArg lam (ih h y).1,rfl⟩

def instanceOf (t) := eval t (v 1) (eta (v 0)) (v 0 ⬝ ident)

theorem eligible (a : Passive 3 1 t) : Scope 2 (instanceOf t) ∧ Normal (instanceOf t) := by
  refine ⟨scopeSub a.1 ?_,a.valid (σ:=tripleEnv (v 1) (eta (v 0)) (v 0 ⬝ ident)) ?_⟩
  · apply three <;> simp [tripleEnv,push,one,eta,wk,ident]
  · apply three <;> simp [tripleEnv,push,one,eta,wk,ident,Head]

theorem origAt (x) (a : Scope 3 t) :
    original x (instanceOf t) = eval t x (eta (v 0)) (v 0 ⬝ ident) := by
  rw [original,instanceOf,useTwo,evalSub a,subEta]
  rfl

theorem afterAt (cx : Closed x) (a : Scope 3 t) :
    divided x (instanceOf t) = eval t x (eta (v 0)) (v 1 ⬝ ident) := by
  have h : ∀ i, i < 3 → Piece 0 initial
      (tripleEnv (v 1) (eta (v 0)) (v 0 ⬝ ident) i)
      (tripleEnv (v 3) (eta (v 0)) (v 1 ⬝ ident) i) :=
    three (.test rfl) (.marker rfl) (.name rfl)
  have g : route 0 initial (instanceOf t) = eval t (v 3) (eta (v 0)) (v 1 ⬝ ident) :=
    (follows a h).1
  rw [divided,g,evalSub a,subEta]
  change eval t (wk x) (eta (v 0)) (v 1 ⬝ ident) = _
  rw [wk,fixedRen cx]

theorem simple (cx : Closed x) (h : Splits x) : Simple x := by
  intro p q a b e
  have z := h _ _ (eligible a).1 (eligible b).1 (eligible a).2 (eligible b).2
    (by rw [origAt _ a.1,origAt _ b.1]; exact e)
  rw [afterAt cx a.1,afterAt cx b.1] at z
  let σ := put 1 (lam (v 2))
  have j := z.inst σ
  simp only [evalSub a.1,evalSub b.1,fixed cx,subEta,sub,fixed DeedProbe.safeI.1] at j
  have t : σ 1 ⬝ ident ≈β v 1 := (Par.beta (idle (v 2)) (idle ident)).conv
  exact (changeSides (evalCongr a.1 (.refl _) (.refl _) t)
    (evalCongr b.1 (.refl _) (.refl _) t)).mp j

theorem criterion (cx : Closed x) : Splits x ↔ Simple x :=
  ⟨simple cx,split cx⟩

end FrontierResearch.Hierarchy.Fork
