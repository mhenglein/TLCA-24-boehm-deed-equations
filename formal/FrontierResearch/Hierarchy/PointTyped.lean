import FrontierResearch.Hierarchy.PointMachine

/-! Small terms can accept arbitrary general data. General terms
can always be applied to small terms. A marker retains its open
meaning even when reduced under a binder. -/
namespace FrontierResearch.Hierarchy.OpenLaw
open T Trace Budget Merge Plotkin
local infixl:72 " ⬝ " => T.ap

abbrev Ctx := Nat → Bool

def enter (e : Ctx) (b : Bool) : Ctx
  | 0 => b
  | i+1 => e i

def Le (k j : Bool) := k = true → j = true

/-- True denotes the smaller class. The depth d counts binders
crossed since assigning the tail tags. -/
inductive View (c : Model) : Ctx → Nat → Bool → T → T → Prop where
  | name {e d k i} : Le k (e i) → View c e d k (v i) (v i)
  | atom {e d k} (i) : View c e d k (labels 2 i) (v (i+d))
  | abs {e d k p x} : View c (enter e (!k)) (d+1) k p x → View c e d k (lam p) (lam x)
  | app {e d k j p q x y} : Le k j → View c e d j p x → View c e d (!j) q y →
      View c e d k (p ⬝ q) (x ⬝ y)
  | main {e d k p x} : View c e d false p x → View c e d k (call c.op p) (c.x ⬝ x)
  | wrap {e d k p x y} : View c e d false p x → x ≈β c.op c.x y →
      View c e d k (box p) (c.x ⬝ y)
  | fst {e d k r p z u x w} : View c e d false r u → View c e d false p x →
      View c e d false z w → View c e d k (fstCall r p z) (fstCall u x w)
  | snd {e d k s v} : View c e d false s v → View c e d k (sndCall s) (sndCall v)
  | link {e d k p q x y} : View c e d false p x → View c e d false q y →
      View c e d k (cell p q) (cell x y)

variable {c : Model} {d i : Nat} {e f : Ctx} {k j : Bool} {p q x y : T}

theorem View.mono (a : View c e d k p x) (b : ∀ i, Le (e i) (f i)) (l : Le j k) :
    View c f d j p x := by
  induction a generalizing f j with
  | @name _ _ _ i h => exact .name (fun g => b i (h (l g)))
  | atom => exact .atom _
  | abs _ ih =>
    apply View.abs
    apply ih _ l
    intro i
    cases i with
    | zero => simp only [Le,enter,Bool.not_eq_true'] at *; cases j <;> simp_all
    | succ => exact b _
  | app g _ _ u w => exact .app (fun h => g (l h)) (u b id) (w b id)
  | main _ ih => exact .main (ih b id)
  | wrap _ h ih => exact .wrap (ih b id) h
  | fst _ _ _ left right z => exact .fst (left b id) (right b id) (z b id)
  | snd _ ih => exact .snd (ih b id)
  | link _ _ left right => exact .link (left b id) (right b id)

theorem View.gen (a : View c e d k p x) : View c e d false p x :=
  a.mono (fun _ => id) (by simp [Le])

theorem View.smallApp (a : View c e d true p x) (b : View c e d k q y) :
    View c e d true (p ⬝ q) (x ⬝ y) := .app id a b.gen

theorem View.generalApp (a : View c e d k p x) (b : View c e d true q y) :
    View c e d false (p ⬝ q) (x ⬝ y) := .app id a.gen b

theorem View.reader (c e d) :
    View c e d true (OpenLaw.reader c.op) (eta c.x) := by
  unfold eta wk
  rw [fixedRen c.closed]
  have g := (gateData (job c.op)).1
  unfold OpenLaw.reader useGate wk
  rw [fixedRen g]
  exact .abs (.main (.name (by simp [Le])))

def Realizes (c : Model) (o : Op) :=
  ∀ {e d a x p y}, View c e d true a x → View c e d false p y →
    View c e d false (o a p) (o x y)

theorem View.merger {r s t u v w} (l : View c e d false r u) (j : View c e d false s v)
    (a : View c e d false t w) : View c e d k (merge r s t) (merge u v w) :=
  .fst l a (.snd j)

end FrontierResearch.Hierarchy.OpenLaw
