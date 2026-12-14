import FrontierResearch.Hierarchy.PointFrame

/-! Lift local substitutions through a whole history, moving the
external readings by the change in binder depth. -/
namespace FrontierResearch.Hierarchy.Slide
open T Trace Budget Layer
open OpenLaw (Ctx Le enter asSub)
local infixl:72 " ⬝ " => T.ap

variable {m : Model} {d n : Nat} {e f : Ctx} {i : Option Bool} {k j : Bool}
  {p q x y : T} {l : Stack} {σ τ : Env} {ρ : Nat → Nat}

theorem Cut.renamed {z t : T} {r : Stack} (h : Cut m.sem d x l z r t)
    (g : Higher d n ρ) : Cut m.sem n (ren ρ x) (l.map (ren ρ)) (ren ρ z)
      (r.map (ren ρ)) (ren ρ t) := by
  have u : ren ρ = sub (fun i => v (ρ i)) := funext (asSub ρ)
  rw [u]
  exact h.inst (fun i => congrArg T.v (g i))

theorem Read.rename (a : Read m e d i p x l) (b : ∀ i, Le (e i) (f (ρ i)))
    (g : Higher d n ρ) : Read m f n i (ren ρ p) (ren ρ x) (l.map (ren ρ)) := by
  induction a generalizing ρ f n with
  | name h => exact .name (fun j => b _ (h j))
  | atom j => rw [labels,fixedRen (tagClosed _),renOver g]; exact .atom _
  | abs _ ih =>
    apply Read.abs
    apply ih _ g.more
    intro i
    cases i with
    | zero => exact id
    | succ => exact b _
  | app h _ _ r t => exact .app h (r b g) (t b g)
  | pay _ _ h r t =>
    exact .pay (r b g) (t b g) (h.map (ren ρ) (fun v => v.rename _))
  | front _ _ h r t =>
    rw [asSub,subFront,← asSub,← asSub,ren,renOver g]
    exact .front (r b g) (t b g) (h.renamed g)
  | rear _ r => rw [asSub,subRear,← asSub]; exact .rear (r b g)
  | slot _ _ r t => rw [asSub,subSlot,← asSub,← asSub]; exact .slot (r b g) (t b g)

theorem Read.rise (a : Read m e d i p x []) (b) :
    Read m (enter e b) (d+1) i (wk p) (wk x) [] :=
  a.rename (fun _ => id) (higherSucc _)

theorem Read.subst (a : Read m e d i p x l)
    (b : ∀ j, Read m f n (some (e j)) (σ j) (τ j) []) (g : Above d n τ) :
    Read m f n i (sub σ p) (sub τ x) (l.map (sub τ)) := by
  induction a generalizing f n σ τ with
  | name h => exact (b _).mono (fun _ => id) (show Le _ _ from h)
  | atom j => rw [labels,fixed (tagClosed _),subOver g]; exact .atom _
  | abs _ ih =>
    apply Read.abs
    apply ih _ g.more
    intro j
    cases j with
    | zero => exact .name id
    | succ j => exact (b j).rise _
  | app h _ _ r t => exact .app h (r b g) (t b g)
  | pay _ _ h r t => exact .pay (r b g) (t b g) (h.inst _)
  | front _ _ h r t =>
    rw [subFront,sub,subOver g]
    exact .front (r b g) (t b g) (h.inst g)
  | rear _ r => rw [subRear]; exact .rear (r b g)
  | slot _ _ r t => rw [subSlot]; exact .slot (r b g) (t b g)

theorem Read.beta (a : Read m (enter e (!j)) (d+1) (some j) p x [])
    (b : Read m e d (some (!j)) q y []) (h : Le k j) :
    Read m e d (some k) (sub (one q) p) (sub (one y) x) [] := by
  apply Read.mono (i:=some j) (j:=some k) (e:=e) (f:=e) _ (fun _ => id) h
  apply a.subst _ (aboveOne _ _)
  intro i
  cases i with
  | zero => exact b
  | succ => exact .name id

end FrontierResearch.Hierarchy.Slide
