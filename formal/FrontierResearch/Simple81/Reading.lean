import FrontierResearch.Simple81.Translate

/-! Reading the two fields of the translation, including expressions
between the individual contractions of a projection or a self-call. -/
namespace FrontierResearch.Simple81
open T Trace Plotkin
local infixl:72 " ⬝ " => T.ap

inductive Kind where
  | small | data | obj | fn

inductive Role where
  | small | data | obj

def Role.kind : Role → Kind
  | .small => .small
  | .data => .data
  | .obj => .obj

abbrev Ctx := Nat → Role
def enter (Γ : Ctx) (a : Role) : Ctx
  | 0 => a
  | i+1 => Γ i

/-- Read Γ b k t x means that t has reading x at sort k.
The distinguished closed token denotes b under any number of binders. -/
inductive Read : Ctx → T → Kind → T → T → Prop where
  | name {Γ b k} (i) : (Γ i).kind = k → Read Γ b k (v i) (v i)
  | token {Γ b} : Read Γ b .small loop b
  | ap {Γ b p q x y} : Read Γ b .small p x → Read Γ b .data q y →
      Read Γ b .small (p ⬝ q) (x ⬝ y)
  | abs {Γ b p x} : Read (enter Γ .data) (wk b) .small p x →
      Read Γ b .small (lam p) (lam x)
  | data {Γ b p x} : Read Γ b .small p x → Read Γ b .data p x
  | lam {Γ b p x} : Read (enter Γ .small) (wk b) .data p x →
      Read Γ b .data (lam p) (lam x)
  | raw {Γ b p x} : Read Γ b .obj p x → Read Γ b .data (raw p) x
  | pick {Γ b r g x y} : Read Γ b .data r x → Read Γ b .fn g y →
      Read Γ b .data (konst ⬝ r ⬝ g) x
  | keep {Γ b r g x y} : Read Γ b .data r x → Read Γ b .fn g y →
      Read Γ b .data (lam (wk r) ⬝ g) x
  | run {Γ b g p x y} : Read Γ b .fn g x → Read Γ b .obj p y →
      Read Γ b .obj (g ⬝ p) (x ⬝ y)
  | pair {Γ b r g x y} : Read Γ b .data r x → Read Γ b .fn g y → y ≈β eta x →
      Read Γ b .obj (pair r g) x
  | box {Γ b t x} : Read Γ b .small t x → Read Γ b .obj (box t) x
  | supply {Γ b p n x y} : Read (enter Γ .small) (wk b) .obj p x →
      Read Γ b .small n y → Read Γ b .obj (lam p ⬝ n) (lam x ⬝ y)
  | fn {Γ b p x} : Read (enter Γ .obj) (wk b) .obj p x →
      Read Γ b .fn (lam p) (lam x)
  | method {Γ b p x} : Read Γ b .obj p x → Read Γ b .fn (p ⬝ second) (eta x)
  | skip {Γ b r g x y} : Read Γ b .data r x → Read Γ b .fn g y →
      Read Γ b .fn (second ⬝ r ⬝ g) y
  | take {Γ b g y} : Read Γ b .fn g y → Read Γ b .fn (ident ⬝ g) y

variable {Γ Λ : Ctx} {b c p x t y : T} {k : Kind} {ρ : Nat → Nat} {σ τ : Env}

theorem Read.var (Γ b i) : Read Γ b (Γ i).kind (v i) (v i) := .name _ rfl

theorem upWk (ρ t) : ren (up ρ) (wk t) = wk (ren ρ t) := by
  rw [wk,renRen,renRen]; rfl

theorem extend {a : Role} (e : ∀ i, Γ i = Λ (ρ i)) :
    ∀ i, enter Γ a i = enter Λ a (up ρ i) := by
  intro i; cases i with
  | zero => rfl
  | succ => exact e _

theorem Read.rename (h : Read Γ b k p x) (e : ∀ i, Γ i = Λ (ρ i)) :
    Read Λ (ren ρ b) k (ren ρ p) (ren ρ x) := by
  induction h generalizing Λ ρ with
  | name i j => exact .name _ ((congrArg Role.kind (e i)).symm.trans j)
  | token => exact .token
  | ap _ _ l r => exact .ap (l e) (r e)
  | abs _ ih => exact .abs (by rw [← upWk]; exact ih (extend e))
  | data _ ih => exact .data (ih e)
  | lam _ ih => exact .lam (by rw [← upWk]; exact ih (extend e))
  | raw _ ih => exact .raw (ih e)
  | pick _ _ l r => exact .pick (l e) (r e)
  | keep _ _ l r =>
    simp only [ren,upWk]
    exact .keep (l e) (r e)
  | run _ _ l r => exact .run (l e) (r e)
  | pair _ _ eq l r =>
    rw [asRen ρ (Plotkin.pair ..),subPair,← asRen,← asRen]
    apply Read.pair (l e) (r e)
    rw [asRen,asRen,← subEta]
    exact eq.inst _
  | box _ ih => exact .box (ih e)
  | supply _ _ l r => exact .supply (by rw [← upWk]; exact l (extend e)) (r e)
  | fn _ ih => exact .fn (by rw [← upWk]; exact ih (extend e))
  | method _ ih => simp only [eta,ren,upWk]; exact .method (ih e)
  | skip _ _ l r => exact .skip (l e) (r e)
  | take _ ih => exact .take (ih e)

theorem Read.lift (h : Read Γ b k p x) (a) :
    Read (enter Γ a) (wk b) k (wk p) (wk x) := h.rename (fun _ => rfl)

def ReadsEnv (Γ Λ : Ctx) (b : T) (σ τ : Env) :=
  ∀ i, Read Λ b (Γ i).kind (σ i) (τ i)

theorem ReadsEnv.lift (h : ReadsEnv Γ Λ b σ τ) (a) :
    ReadsEnv (enter Γ a) (enter Λ a) (wk b) (ext σ) (ext τ) := by
  intro i; cases i with
  | zero => exact .name _ rfl
  | succ i => exact (h i).lift _

theorem Read.inst (h : Read Γ b k p x) (e : ReadsEnv Γ Λ c σ τ) (j : sub τ b = c) :
    Read Λ c k (sub σ p) (sub τ x) := by
  induction h generalizing Λ c σ τ with
  | name i g => rw [← g]; exact e i
  | token => rw [j]; exact .token
  | ap _ _ l r => exact .ap (l e j) (r e j)
  | abs _ ih => exact .abs (ih (e.lift _) (by rw [throughWk,j]))
  | data _ ih => exact .data (ih e j)
  | lam _ ih => exact .lam (ih (e.lift _) (by rw [throughWk,j]))
  | raw _ ih => exact .raw (ih e j)
  | pick _ _ l r => exact .pick (l e j) (r e j)
  | keep _ _ l r =>
    simp only [sub,throughWk]
    exact .keep (l e j) (r e j)
  | run _ _ l r => exact .run (l e j) (r e j)
  | pair _ _ eq l r =>
    rw [subPair]
    exact .pair (l e j) (r e j) (by rw [← subEta]; exact eq.inst _)
  | box _ ih => exact .box (ih e j)
  | supply _ _ l r =>
    exact .supply (l (e.lift _) (by rw [throughWk,j])) (r e j)
  | fn _ ih => exact .fn (ih (e.lift _) (by rw [throughWk,j]))
  | method _ ih => rw [subEta]; exact .method (ih e j)
  | skip _ _ l r => exact .skip (l e j) (r e j)
  | take _ ih => exact .take (ih e j)

theorem Read.plug {a : Role} (h : Read (enter Γ a) (wk b) k p x)
    (g : Read Γ b a.kind t y) : Read Γ b k (sub (one t) p) (sub (one y) x) := by
  apply h.inst _ (dropWk ..)
  intro i; cases i with
  | zero => exact g
  | succ => exact .var ..

end FrontierResearch.Simple81
