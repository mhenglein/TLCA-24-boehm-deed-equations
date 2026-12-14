import FrontierResearch.Hierarchy.PointPeriodic

/-! A protected orbit that exposes an expansion under each layer.
Cancellation of the expansion is used only on rigid terms. -/
namespace FrontierResearch.Hierarchy.Windowed
open T Rows Trace Plotkin Budget
open Rotation (iter)
local infixl:72 " ⬝ " => T.ap

def layer (p) := tag 0 ⬝ eta p

theorem stable (p) : layer (eta p) ≈β layer p :=
  (Conv.refl _).app (etaLam _)

theorem layerCongr {x y} (e : x ≈β y) : layer x ≈β layer y :=
  (Conv.refl _).app (etaCongr e)

theorem layerHard (p) : Rigid (layer p) :=
  rigidApp (rigidApp rigidLoop _) _

theorem wkHard {p} (h : Rigid p) : Rigid (wk p) := by
  intro t e
  have g := e.inst (one ident)
  rw [dropWk,sub] at g
  exact h _ g

theorem strip {p q} (hp : Rigid p) (hq : Rigid q) (e : eta p ≈β eta q) : p ≈β q := by
  have g := (cancel (wkHard hp) (wkHard hq) ((wrap_iff 1 _ _).mp e)).1.inst (one ident)
  rwa [dropWk,dropWk] at g

theorem reflectLayer {p q} (hp : Rigid p) (hq : Rigid q) (e : layer p ≈β layer q) :
    p ≈β q :=
  strip hp hq ((Merge.label ..).mp e)

theorem stepInside {w p q} (h : Head p) (s : Step w (eta p) q) :
    ∃ r, Step w p r ∧ q = eta r := by
  cases s with
  | abs s =>
    generalize e : wk p = t at s
    cases s with
    | app j k =>
      cases k
      rw [← e] at j
      obtain ⟨u,_,rfl⟩ := unren j.par
      have y := j.inst (s:=one ident) (u:=one ident) (fun _ => stay _ _)
      change Step w (sub (one ident) (wk p)) (sub (one ident) (wk u)) at y
      rw [dropWk,dropWk] at y
      exact ⟨_,y,rfl⟩
    | beta => exact (renHead h _ _ e).elim

theorem layerPath {p q} (j : Path 0 p q) : Path 0 (layer p) (layer q) :=
  (((j.lift wk (fun s => s.rename _)).app _).abs).arg _

def call (d f x : T) := d ⬝ d ⬝ f ⬝ x ⬝ ident
def source := wrap 3 (v 0 ⬝ layer (call (v 3) (v 2) (v 2 ⬝ v 1)))
def roll (f x) := call (Budget.gate source) f x

theorem subRoll (σ f x) : sub σ (roll f x) = roll (sub σ f) (sub σ x) := by
  simp only [roll,call,sub,fixed (gateData _).1]
  rfl

theorem change {f g x y} (p : f ≈β g) (q : x ≈β y) : roll f x ≈β roll g y :=
  (((Conv.refl _).app p).app q).app (.refl _)

theorem advance (f x) :
    Path 0 (result source ⬝ f ⬝ x ⬝ ident) (layer (roll f (f ⬝ x))) := by
  have h := deliver 2 (layer (call (v 3) (v 2) (v 2 ⬝ v 1)))
    (fun _ => Budget.gate source) (push ident (push x (one f)))
  simp only [layer,call,subEta,sub,fixed (tagClosed _)] at h
  exact joinFree h (Budget.identity _)

theorem expand (f x) : roll f x ≈β layer (roll f (f ⬝ x)) :=
  ((((release source).app _).app _).app _).conv.trans (advance ..).conv

theorem rigid (f x) : Rigid (roll f x) :=
  fun p e => layerHard _ p ((expand ..).symm.trans e)

/-- The exposed layers end in a single command. -/
inductive Track (f x : T) : Nat → T → Prop where
  | call {i g y} : f ≈β g → iter f x i ≈β y → Track f x i (roll g y)
  | next {i t} : Track f x (i+1) t → Track f x i (layer t)

variable {f g x y : T} {i : Nat}

theorem Track.head {t} (h : Track f x i t) : Head t := by
  cases h <;> simp [Head,layer,roll,Windowed.call]

theorem Track.inner {t r} (h : Track f x i t) (e : t = layer r) : Track f x (i+1) r := by
  cases h with
  | call => cases e
  | @next _ p j =>
    have u : wk p = wk r := by simpa [layer,eta] using e
    have v := congrArg (sub (one ident)) u
    rw [dropWk,dropWk] at v
    exact v ▸ j

theorem Track.matching {t} (h : Track f x i t) (k : Track g y i t) :
    f ≈β g ∧ ∃ j, iter f x j ≈β iter g y j := by
  induction h with
  | @call i _ _ a b =>
    cases k with
    | call c d => exact ⟨a.trans c.symm, i, b.trans d.symm⟩
  | next _ ih => exact ih (k.inner rfl)

theorem Track.finish {p w q} (h : Track f x i p) (step : Step w p q) :
    ∃ t, Path 0 q t ∧ (w = false → q = t) ∧ Track f x i t := by
  induction h generalizing q with
  | @call i g y a b =>
    cases step with
    | app j m =>
      rw [still (p:=ident) trivial m.par]
      cases j with
      | app j u =>
        cases j with
        | app j v =>
          have c := a.trans v.par.conv
          have d := b.trans u.par.conv
          rcases opened j with rfl|⟨rfl,path⟩
          · exact ⟨_,.nil,fun _ => rfl,.call c d⟩
          · exact ⟨_,joinFree (((path.app _).app _).app _) (advance ..),by simp,
              .next (.call c (c.app d))⟩
  | next h ih =>
    cases step with
    | app j m =>
      rw [tagStill j.par]
      obtain ⟨_,u,rfl⟩ := stepInside h.head m
      obtain ⟨_,p,e,k⟩ := ih u
      exact ⟨_,layerPath p,fun b => congrArg layer (e b),.next k⟩

end FrontierResearch.Hierarchy.Windowed
