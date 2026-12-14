import FrontierResearch.Hierarchy.PointDistinct

/-! Ordinary substitution acts on the readings too. Tail tag i
always denotes the same external variable under local binders. -/
namespace FrontierResearch.Hierarchy.OpenLaw
open T Budget Trace Merge
local infixl:72 " ⬝ " => T.ap

variable {c : Model} {d m : Nat} {e f : Ctx} {k j : Bool} {p q x y : T}
  {ρ : Nat → Nat} {σ τ : Env}

theorem asSub (ρ p) : ren ρ p = sub (fun i => v (ρ i)) p := by
  rw [← subId (ren ρ p),subRen]

theorem View.rename (a : View c e d k p x) (b : ∀ i, Le (e i) (f (ρ i)))
    (g : ∀ i, ρ (i+d) = i+m) : View c f m k (ren ρ p) (ren ρ x) := by
  induction a generalizing f m ρ with
  | name h => exact .name (fun u => b _ (h u))
  | atom i => rw [labels,fixedRen (tagClosed _),ren,g]; exact .atom _
  | @abs e d k _ _ _ ih =>
    apply View.abs
    apply ih
    · intro i
      cases i with
      | zero => exact id
      | succ => exact b _
    · intro i
      rw [Nat.add_succ,up,g]; rfl
  | app h _ _ l r => exact .app h (l b g) (r b g)
  | main _ ih =>
    rw [asSub,callSub,ren,fixedRen c.closed,← asSub]
    exact .main (ih b g)
  | wrap _ h ih =>
    rw [asSub,boxSub,ren,fixedRen c.closed,← asSub]
    apply View.wrap (ih b g)
    rw [asSub,asSub]
    have w := h.inst (fun i => v (ρ i))
    rw [c.op.subst,fixed c.closed] at w
    exact w
  | fst _ _ _ l r z =>
    simp only [fstCall,pushF,ren,fixedRen (gateData _).1,fixedRen DeedProbe.safeI.1]
    exact .fst (l b g) (r b g) (z b g)
  | snd _ ih =>
    simp only [sndCall,pushG,ren,fixedRen (gateData _).1,fixedRen DeedProbe.safeI.1]
    exact .snd (ih b g)
  | link _ _ l r =>
    simp only [cell,ren,fixedRen (tagClosed _)]
    exact .link (l b g) (r b g)

theorem View.rise (a : View c e d k p x) (i) :
    View c (enter e i) (d+1) k (wk p) (wk x) :=
  a.rename (fun _ => id) (fun _ => rfl)

theorem View.subst (a : View c e d k p x) (b : ∀ i, View c f m (e i) (σ i) (τ i))
    (g : ∀ i, τ (i+d) = v (i+m)) :
    View c f m k (sub σ p) (sub τ x) := by
  induction a generalizing f m σ τ with
  | name h => exact (b _).mono (fun _ => id) h
  | atom i => rw [labels,fixed (tagClosed _),sub,g]; exact .atom _
  | abs _ ih =>
    apply View.abs
    apply ih
    · intro i
      cases i with
      | zero => exact .name id
      | succ i => exact (b i).rise _
    · intro i
      rw [Nat.add_succ,ext,g,Nat.add_succ]; rfl
  | app h _ _ l r => exact .app h (l b g) (r b g)
  | main _ ih =>
    rw [callSub,sub,fixed c.closed]
    exact .main (ih b g)
  | wrap _ h ih =>
    rw [boxSub,sub,fixed c.closed]
    apply View.wrap (ih b g)
    have w := h.inst τ
    rw [c.op.subst,fixed c.closed] at w
    exact w
  | fst _ _ _ l r z =>
    simp only [fstCall,pushF,sub,fixed (gateData _).1,fixed DeedProbe.safeI.1]
    exact .fst (l b g) (r b g) (z b g)
  | snd _ ih =>
    simp only [sndCall,pushG,sub,fixed (gateData _).1,fixed DeedProbe.safeI.1]
    exact .snd (ih b g)
  | link _ _ l r =>
    simp only [cell,sub,fixed (tagClosed _)]
    exact .link (l b g) (r b g)

theorem View.beta (a : View c (enter e (!j)) (d+1) j p x) (b : View c e d (!j) q y)
    (h : Le k j) : View c e d k (sub (one q) p) (sub (one y) x) := by
  apply View.mono _ (fun _ => id) h
  apply a.subst
  · intro i
    cases i with
    | zero => exact b
    | succ i => exact .name id
  · intro i
    rw [Nat.add_succ]; rfl

end FrontierResearch.Hierarchy.OpenLaw
