import FrontierResearch.Hierarchy.PointTyped

/-! Unique readings. In particular neither a gate nor Δ can
receive the smaller type, so their self-applications cannot be
assembled by an ordinary application rule. -/
namespace FrontierResearch.Hierarchy.OpenLaw
open T Budget Merge Trace
local infixl:72 " ⬝ " => T.ap

variable {c : Model} {d i : Nat} {e f : Ctx} {k j : Bool} {p q r t x y : T}

theorem View.noDelta (a : View c e d true delta x) : False := by
  cases a with
  | abs a =>
    cases a with
    | app h l _ =>
      cases l with | name b => exact Bool.false_ne_true (b (h rfl))

theorem View.noGate (a : View c e d true (Budget.gate t) x) : False := by
  cases a with
  | abs a =>
    cases a with
    | app h l _ =>
      cases l with
      | app g b _ =>
        cases b with
        | app j f _ =>
          cases f with | name z => exact Bool.false_ne_true (z (j (g (h rfl))))

theorem View.noLoop (a : View c e d k loop x) : False := by
  cases a with
  | @app _ _ _ j _ _ _ _ _ l r =>
    cases j with
    | true => exact l.noDelta
    | false => exact r.noDelta

theorem View.noStart (a : View c e d k (start t) x) : False := by
  cases a with
  | @app _ _ _ j _ _ _ _ _ l r =>
    cases j with
    | true => exact l.noGate
    | false => exact r.noGate

theorem View.noFirst (a : View c e d k (start t ⬝ p) x) : False := by
  cases a with | app _ l _ => exact l.noStart

theorem View.noTwo (a : View c e d k (start t ⬝ p ⬝ q) x) (g : Budget.gate t ≠ Budget.gate progG) :
    False := by
  generalize h : start t ⬝ p ⬝ q = w at a
  cases a with
  | app _ l _ => cases h; exact l.noFirst
  | snd => exact g (ap.inj (ap.inj (ap.inj h).1).1).1
  | _ => cases h

theorem View.noThree (a : View c e d k (start progF ⬝ p ⬝ q ⬝ r) x) : False := by
  generalize h : start progF ⬝ p ⬝ q ⬝ r = w at a
  cases a with
  | app _ l _ => cases h; exact l.noTwo diffFG
  | _ => cases h

theorem View.noBoxHead (a : View c e d k (tag 1) x) : False := by
  generalize h : tag 1 = w at a
  cases a with
  | atom i =>
    have g := congrArg lead (ap.inj h).2
    simp [towerLead] at g; omega
  | app _ l _ => cases h; exact l.noLoop
  | _ => cases h

theorem View.noLinkHead (a : View c e d k (tag 0 ⬝ p) x) : False := by
  generalize h : tag 0 ⬝ p = w at a
  cases a with
  | app _ l _ =>
    cases h
    generalize y : tag 0 = w at l
    cases l with
    | atom i =>
      have g := congrArg lead (ap.inj y).2
      simp [towerLead] at g
    | app _ u _ => cases y; exact u.noLoop
    | _ => cases y
  | _ => cases h

theorem fstCongr {u v w} (a : p ≈β u) (b : q ≈β v) (j : r ≈β w) :
    fstCall p q r ≈β fstCall u v w :=
  ((((Conv.refl _).app a).app b).app j).app (.refl _)

theorem sndCongr (a : p ≈β q) : sndCall p ≈β sndCall q :=
  ((Conv.refl _).app a).app (.refl _)

theorem cellCongr (a : p ≈β x) (b : q ≈β y) : cell p q ≈β cell x y :=
  ((Conv.refl _).app a).app b

theorem View.unique (a : View c e d k p x) (b : View c f d j p y) : x ≈β y := by
  induction a generalizing f j y with
  | name => cases b; exact .refl _
  | @atom _ _ _ i =>
    generalize h : labels 2 i = u at b
    cases b with
    | atom j => rw [(labelsTagged 2).2 h]; exact .refl _
    | app _ l _ => cases h; exact l.noLoop.elim
    | _ => cases h
  | abs _ ih =>
    cases b with
    | abs g => exact (ih g).abs
  | app _ a _ l r =>
    cases b with
    | app _ g h => exact (l g).app (r h)
    | atom => exact a.noLoop.elim
    | wrap => exact a.noBoxHead.elim
    | main => exact (a.noTwo (diffG c.op)).elim
    | fst => exact a.noThree.elim
    | snd => exact a.noFirst.elim
    | link => exact a.noLinkHead.elim
  | main _ ih =>
    cases b with
    | app _ l _ => exact (l.noTwo (diffG c.op)).elim
    | main h => exact (Conv.refl _).app (ih h)
  | wrap _ g ih =>
    cases b with
    | app _ l _ => exact l.noBoxHead.elim
    | wrap a b => exact c.reflects _ _ (g.symm.trans ((ih a).trans b))
  | fst _ _ _ l r z =>
    cases b with
    | app _ t _ => exact t.noThree.elim
    | fst g h k => exact fstCongr (l g) (r h) (z k)
  | snd _ ih =>
    cases b with
    | app _ t _ => exact t.noFirst.elim
    | snd g => exact sndCongr (ih g)
  | link _ _ l r =>
    cases b with
    | app _ t _ => exact t.noLinkHead.elim
    | link g h => exact cellCongr (l g) (r h)

end FrontierResearch.Hierarchy.OpenLaw
