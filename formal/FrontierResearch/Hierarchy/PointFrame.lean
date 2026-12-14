import FrontierResearch.Hierarchy.PointTrack

/-! Coherence of the two sorts of readings. On the tape the
vertices themselves agree. On terms compare common completions. -/
namespace FrontierResearch.Hierarchy.Slide
open T Trace Budget
open OpenLaw (Ctx)
local infixl:72 " ⬝ " => T.ap

variable {m : Model} {d : Nat} {e f : Ctx} {i j : Option Bool} {k b : Bool}
  {p q t x y u z : T} {l r : Stack}

theorem Read.noDelta (h : Read m e d (some true) delta x l) : False := by
  cases h with
  | abs a =>
    cases a with
    | app g j _ => cases j with | name s => exact Bool.false_ne_true (s (g rfl))
    | pay j => cases j

theorem Read.noGate (h : Read m e d (some true) (Budget.gate t) x l) : False := by
  cases h with
  | abs a =>
    cases a with
    | app g j _ =>
      cases j with
      | app i z _ =>
        cases z with
        | app b r _ => cases r with | name v => exact Bool.false_ne_true (v (b (i (g rfl))))
        | pay r => cases r
      | pay z => cases z with | pay r => cases r
    | pay j => cases j with | pay z => cases z with | pay r => cases r

theorem Read.noLoop (h : Read m e d (some k) loop x l) : False := by
  cases h with
  | @app _ _ _ j _ _ _ _ _ a b =>
    cases j with
    | true => exact a.noDelta
    | false => exact b.noDelta
  | pay a => cases a

theorem Read.noStart (h : Read m e d (some k) (start t) x l) : False := by
  cases h with
  | @app _ _ _ j _ _ _ _ _ a b =>
    cases j with
    | true => exact a.noGate
    | false => exact b.noGate
  | pay a => cases a

theorem Read.noFirst (h : Read m e d (some k) (start t ⬝ p) x l) : False := by
  cases h with
  | app _ j => exact j.noStart
  | pay j => exact j.noStart

theorem Read.noTwo (h : Read m e d (some k) (start t ⬝ p ⬝ q) x l) : False := by
  cases h with
  | app _ j => exact j.noFirst
  | pay j => exact j.noFirst

theorem Read.noThree (h : Read m e d (some k) (start t ⬝ p ⬝ q ⬝ u) x l) : False := by
  cases h with
  | app _ j => exact j.noTwo
  | pay j => exact j.noTwo

def Agree (i j : Option Bool) (l : Stack) (x : T) (r : Stack) (y : T) :=
  match i,j with
  | some _, some _ => Compatible l x r y
  | none, none => x ≈β y ∧ Same l r
  | _,_ => True

theorem Read.coherent (a : Read m e d i p x l) (g : Read m f d j p y r) :
    Agree i j l x r y := by
  induction a generalizing j f y r with
  | name => cases g; exact Compatible.full (.refl _)
  | @atom _ _ _ h =>
    generalize m : labels 1 h = s at g
    cases g with
    | atom => rw [(labelsTagged 1).2 m]; exact Compatible.full (.refl _)
    | app _ b | pay b => cases m; exact b.noLoop.elim
    | _ => cases m
  | abs _ ih =>
    cases g with
    | abs a => exact Compatible.full (Compatible.done (ih a)).abs
  | app _ a _ ih il =>
    cases g with
    | app _ h b => exact Compatible.full ((Compatible.done (ih h)).app (Compatible.done (il b)))
    | atom => exact a.noLoop.elim
    | pay h b f => exact Compatible.apply (ih h) ((Compatible.done (il b)).trans f)
    | front => exact a.noThree.elim
    | _ => trivial
  | pay a _ eq ih il =>
    cases g with
    | app _ h b =>
      exact (Compatible.apply (Compatible.symm (ih h)) ((Compatible.done (il b)).symm.trans eq)).symm
    | atom => exact a.noLoop.elim
    | pay h b j => exact Compatible.take (ih h) (eq.symm.trans ((Compatible.done (il b)).trans j))
    | front => exact a.noThree.elim
    | _ => trivial
  | front _ _ h ih il =>
    cases g with
    | app _ a | pay a => exact a.noThree.elim
    | front a b j =>
      have ⟨s,t⟩ := il b
      exact (h.longer (Compatible.done (ih a)) (.same t s)).compare j
  | rear _ ih =>
    cases g with
    | rear h => exact ⟨Compatible.done (ih h),.nil⟩
    | _ => trivial
  | slot _ _ ih il =>
    cases g with
    | slot a b =>
      have ⟨s,t⟩ := il b
      exact ⟨s,.cons (Compatible.done (ih a)) t⟩
    | _ => trivial

theorem Read.unique (a : Read m e d (some k) p x []) (g : Read m f d (some b) p y []) :
    x ≈β y := Compatible.done (a.coherent g)

end FrontierResearch.Hierarchy.Slide
