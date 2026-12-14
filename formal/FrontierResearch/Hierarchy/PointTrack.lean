import FrontierResearch.Hierarchy.PointWindow

/-! A typed reading of a term with an optional outstanding list of
arguments, or a tape with a list of vertices and a final copy. -/
namespace FrontierResearch.Hierarchy.Slide
open T Trace Budget
open OpenLaw (Ctx enter Le)
local infixl:72 " ⬝ " => T.ap

structure Model where
  code : Code
  sem : Sem
  env : Env

/-- With index none the two labels are the terminal value and
the list of cells. With index some k they are the value after
paying the list of arguments and the list still to be paid. -/
inductive Read (m : Model) : Ctx → Nat → Option Bool → T → T → Stack → Prop
  | name {e d k i} : Le k (e i) → Read m e d (some k) (v i) (v i) []
  | atom {e d k} (i) : Read m e d (some k) (labels 1 i) (Layer.over d (m.env i)) []
  | abs {e d k p x} : Read m (enter e (!k)) (d+1) (some k) p x [] →
      Read m e d (some k) (lam p) (lam x) []
  | app {e d k j p q x y} : Le k j → Read m e d (some j) p x [] →
      Read m e d (some (!j)) q y [] → Read m e d (some k) (p ⬝ q) (x ⬝ y) []
  | pay {e d k p q x y u s} : Read m e d (some true) p x (u::s) →
      Read m e d (some false) q y [] → y ≈β u → Read m e d (some k) (p ⬝ q) x s
  | front {e d k p z x w l r t} : Read m e d (some false) p x [] →
      Read m e d none z w l → Cut m.sem d x l w r t →
      Read m e d (some k) (Slide.front m.code p z) (Layer.over d m.sem.y ⬝ t) r
  | rear {e d p x} : Read m e d (some false) p x [] →
      Read m e d none (Slide.rear m.code p) x []
  | slot {e d p z x w l} : Read m e d (some false) p x [] →
      Read m e d none z w l → Read m e d none (Slide.slot p z) w (x::l)

def Weaker : Option Bool → Option Bool → Prop
  | none, none => True
  | some i, some j => Le i j
  | _, _ => False

variable {m : Model} {d : Nat} {e f : Ctx} {i j : Option Bool} {k b : Bool}
  {p q x y u : T} {l : Stack}

theorem weak (i) : Weaker i i := by cases i; exact trivial; exact fun h => h

theorem Read.mono (h : Read m e d i p x l) (g : ∀ a, Le (e a) (f a)) (b : Weaker j i) :
    Read m f d j p x l := by
  induction h generalizing f j <;> cases j <;> try contradiction
  case name.some i h _ => exact .name (fun u => g _ (h (b u)))
  case atom.some => exact .atom _
  case abs.some _ _ _ _ _ _ ih k =>
    apply Read.abs
    apply ih _ b
    intro i
    cases i with
    | zero => simp only [Weaker,Le,enter,Bool.not_eq_true'] at *; cases k <;> simp_all
    | succ => exact g _
  case app.some j _ _ r t _ => exact .app (fun u => j (b u)) (r g (weak _)) (t g (weak _))
  case pay.some _ _ a r t _ => exact .pay (r g (weak _)) (t g (weak _)) a
  case front.some _ _ a r t _ => exact .front (r g (weak _)) (t g (weak _)) a
  case rear.none _ ih => exact .rear (ih g (weak _))
  case slot.none _ _ r t => exact .slot (r g (weak _)) (t g (weak _))

theorem Read.gen (a : Read m e d (some k) p x l) : Read m e d (some false) p x l :=
  a.mono (fun _ => id) (by simp [Weaker,Le])

theorem Read.sapp (a : Read m e d (some true) p x []) (h : Read m e d (some k) q y []) :
    Read m e d (some true) (p ⬝ q) (x ⬝ y) [] := .app id a h.gen

theorem Read.seed (a : Read m e d (some false) p x []) (g : x ≈β m.sem.entry d u) :
    Read m e d (some k) (startAt m.code p) (Layer.over d m.sem.y ⬝ u) [] :=
  .front a (.rear a) (.here g (.stop (.refl _)))

end FrontierResearch.Hierarchy.Slide
