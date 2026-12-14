import FrontierResearch.Hierarchy.PointNesting

/-! Keep both ηu and u (ηu) unchanged when splitting off u I.
The last two expressions may themselves be used as operators. -/
namespace FrontierResearch.Hierarchy.Nested
open T Rows Trace Plotkin Contexts Fork Terminal Interpolate
local infixl:72 " ⬝ " => T.ap

inductive Item (n : Nat) (ρ : Cast) : T → T → Prop where
  | old {t u} : Piece n ρ t u → Item n ρ t u
  | extra {i} : ρ i = .target → Item n ρ (v i ⬝ eta (v i)) (v n ⬝ eta (v n))

variable {n k : Nat} {t u p x : T} {ρ : Cast} {σ τ : Env}

theorem Item.rise (a : Item n ρ t u) : Item (n+1) (castUp ρ) (wk t) (wk u) := by
  cases a with
  | old h => exact .old h.up
  | extra e => exact .extra (by simp [castUp,e,Role.shift])

theorem Item.get (a : Item n ρ t u) :
    route n ρ t = u ∧ bare ρ t = false := by
  cases a with
  | old h => exact h.evaluate
  | extra h => simp [route,bare,h,Role.orig,eta,wk,castUp,Role.shift,selected,choice,castPad]

theorem items (a : Scope k t) (b : ∀ i, i < k → Item n ρ (σ i) (τ i)) :
    route n ρ (sub σ t) = sub τ t ∧ bare ρ (sub σ t) = false := by
  induction t generalizing k n σ τ ρ with
  | v i => exact (b i a).get
  | ap _ _ l r =>
    refine ⟨?_,rfl⟩
    simp only [sub,route,(l a.1 b).1,(l a.1 b).2,(r a.2 b).1,Bool.false_eq_true,if_false]
  | lam _ ih =>
    have y : ∀ i, i < k+1 → Item (n+1) (castUp ρ) (ext σ i) (ext τ i) := by
      intro i hi
      cases i with
      | zero => exact .old (.name rfl)
      | succ i => exact (b i (by omega)).rise
    exact ⟨congrArg lam (ih a y).1,rfl⟩

def value (t a p) := applyP t a (eta (v 0)) (v 0 ⬝ eta (v 0)) p
def submitted (t) := value t (v 1) (v 0 ⬝ ident)

theorem submitOK (h : Passive 4 2 t) : Scope 2 (submitted t) ∧ Normal (submitted t) := by
  let σ := quadEnv (v 1) (eta (v 0)) (v 0 ⬝ eta (v 0)) (v 0 ⬝ ident)
  refine ⟨scopeSub (s:=σ) h.1 ?_,h.valid (σ:=σ) ?_⟩ <;>
    apply four <;> simp [σ,quadEnv,tripleEnv,push,one,eta,wk,ident,Head]

theorem beforeSplit (h : Scope 4 t) (x) :
    original x (submitted t) = value t x (v 0 ⬝ ident) := by
  rw [original,useTwo,submitted,value,applySub h]
  rfl

theorem afterSplit (cx : Closed x) (h : Scope 4 t) :
    divided x (submitted t) = value t x (v 1 ⬝ ident) := by
  have a : ∀ i, i < 4 → Item 0 initial
      (quadEnv (v 1) (eta (v 0)) (v 0 ⬝ eta (v 0)) (v 0 ⬝ ident) i)
      (quadEnv (v 3) (eta (v 0)) (v 0 ⬝ eta (v 0)) (v 1 ⬝ ident) i) :=
    four (.old (.test rfl)) (.extra rfl) (.old (.marker rfl)) (.old (.name rfl))
  have g : route 0 initial (submitted t) = value t (v 3) (v 1 ⬝ ident) := (items h a).1
  rw [divided,g,value,applySub h]
  change value t (wk x) (v 1 ⬝ ident) = _
  rw [wk,fixedRen cx]

theorem select (cx : Closed x) (simpX : Simple x) (a : Passive 4 2 t) (b : Passive 4 2 u)
    (e : value t x (v 0 ⬝ ident) ≈β value u x (v 0 ⬝ ident)) :
    value t x (v 1) ≈β value u x (v 1) := by
  have z := Fork.split cx simpX _ _ (submitOK a).1 (submitOK b).1 (submitOK a).2 (submitOK b).2
    (by rw [beforeSplit a.1,beforeSplit b.1]; exact e)
  rw [afterSplit cx a.1,afterSplit cx b.1] at z
  let σ := put 1 (lam (v 2))
  have j := z.inst σ
  simp only [value,applySub a.1,applySub b.1,fixed cx,subEta,sub,fixed DeedProbe.safeI.1] at j
  have g : σ 1 ⬝ ident ≈β v 1 := (Par.beta (idle (v 2)) (idle ident)).conv
  exact (changeSides (applyCongr a.1 (.refl _) (.refl _) (.refl _) g)
    (applyCongr b.1 (.refl _) (.refl _) (.refl _) g)).mp j

end FrontierResearch.Hierarchy.Nested
