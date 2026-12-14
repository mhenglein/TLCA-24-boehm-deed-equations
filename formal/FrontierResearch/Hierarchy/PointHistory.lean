import FrontierResearch.Hierarchy.PointForms
import FrontierResearch.Hierarchy.PointShift

/-! Labelled histories for a reader sampling its own normal forms.
An atom is a local index or a shifted name for a rigid tail tag.
A label records the meaning at the original candidate. -/
namespace FrontierResearch.Hierarchy.Ground
open T Commands Rows Trace Budget Layer
open Candidate
open Hierarchy.Quotient (rigidTag notAtom notLoopApp)
local infixl:72 " ⬝ " => T.ap

structure Frame where
  x : T
  abc : Alphabet
  stream : Env

def tags : Nat → Env
  | 0 => labels 1
  | d+1 => ext (tags d)

theorem tagged (d) : Tagged 1 (tags d) := by
  induction d with
  | zero => exact labelsTagged _
  | succ _ ih => exact ih.lift

theorem tailTag (d i) : tags d (i+d) = labels 1 i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [tags,Nat.add_succ,ext,ih]
    exact fixedRen (tagClosed _) _

noncomputable def mark (p) := unit (v (Diagram.name p))

theorem marks {x y} : mark x = mark y ↔ x ≈β y :=
  ⟨fun e => Diagram.names.mp (v.inj (units e)),fun h =>
    congrArg (fun i => unit (v i)) (Diagram.names.mpr h)⟩

noncomputable def owed (c : Frame) (d : Nat) : Nat → Weight
  | 0 => fun _ => 0
  | i+1 => fun f => -mark (over d (c.stream i)) f

inductive Sees (c : Frame) : Nat → Kind → T → Weight → Prop
  | atom {d} (i) : Sees c d .term (tags d i) (mark (v i))
  | app {d p q x y} : Rigid p → Sees c d .term p (mark x) → Sees c d .term q (mark y) →
      Sees c d .term (p ⬝ q) (mark (x ⬝ y))
  | abs {d p x} : Sees c (d+1) .term p (mark x) → Sees c d .term (lam p) (mark (lam x))
  | box {d h x} : Sees c d .history h (mark x) → Sees c d .term (tag 0 ⬝ h) (mark x)
  | f {d i p x z w} : Sees c d .term p (mark x) → Sees c d .history z w →
      Sees c d .history (F c.abc i p z) (plus (mark (c.x ⬝ x)) w)
  | g {d i} : Sees c d .history (G c.abc i) (owed c d i)
  | pair {d p q u w} : Sees c d .history p u → Sees c d .history q w →
      Sees c d .history (Commands.pair p q) (plus u w)

variable {c : Frame} {d i : Nat} {k : Kind} {x y p q : T} {u v' : Weight} {a b : Env}

theorem atomStill {q} (h : Par (tags d i) q) : q = tags d i := by
  rcases (tagged d).1 i with ⟨_,e⟩|⟨_,_,e⟩ <;> rw [e] at h ⊢
  · cases h; rfl
  · exact tagStill h

theorem Sees.noLoop (h : Sees c d .term p u) : ¬ p ≈β loop := by
  intro e
  cases h with
  | atom i =>
    rcases (tagged d).1 i with ⟨_,j⟩|⟨_,_,j⟩ <;> rw [j] at e
    · exact Reuse.closedVar (tagClosed 0).1 rigidLoop e.symm
    · exact notLoopApp rigidLoop e
  | app z _ _ => exact notLoopApp z e
  | abs => exact rigidLoop _ e.symm
  | box => exact notLoopApp (rigidTag _) e

theorem Sees.noRoot (h : Sees c d .term p u) : p ≠ tag 0 := by
  intro e
  cases h with
  | atom i =>
    rcases (tagged d).1 i with ⟨j,g⟩|⟨j,l,g⟩ <;> rw [g] at e
    · cases e
    · have h : j = 0 := (labelsTagged 0).2 (by simpa [labels] using e)
      omega
  | app _ z _ => exact z.noLoop ((ap.inj e).1 ▸ .refl _)
  | abs => cases e
  | box => cases e

theorem literal {p q : T} (e : p = q) : p ≈β q := e ▸ Conv.refl _

theorem Sees.unique (l : Sees c d k p u) (r : Sees c d k p v') : u = v' := by
  induction l generalizing v' with
  | @atom d i =>
    generalize e : tags d i = t at r
    cases r with
    | atom j => rw [(tagged d).2 e]
    | app j p _ => exact (notAtom (tagged d) j p.noLoop (literal e.symm)).elim
    | abs => exact (hardVar i (tagged d) _ (literal e)).elim
    | box => exact (notAtom (tagged d) (rigidTag 0) (notLoopApp rigidLoop) (literal e.symm)).elim
  | @app d p q x y h i _ l m =>
    generalize e : p ⬝ q = t at r
    cases r with
    | atom j => exact (notAtom (tagged d) h i.noLoop (literal e)).elim
    | app _ a b =>
      cases e
      exact marks.mpr ((marks.mp (l a)).app (marks.mp (m b)))
    | abs => cases e
    | box => exact (i.noRoot (ap.inj e).1).elim
  | @abs d p x j ih =>
    generalize e : lam p = t at r
    cases r with
    | atom i => exact (hardVar i (tagged d) _ (literal e.symm)).elim
    | app | box => cases e
    | abs h =>
      cases e
      exact marks.mpr (marks.mp (ih h)).abs
  | @box d h x _ ih =>
    generalize e : tag 0 ⬝ h = t at r
    cases r with
    | atom i => exact (notAtom (tagged d) (rigidTag 0) (notLoopApp rigidLoop) (literal e)).elim
    | app _ a _ => exact (a.noRoot (ap.inj e).1.symm).elim
    | abs => cases e
    | box j =>
      cases e
      exact ih j
  | @f d i p x z w _ _ l m =>
    generalize e : F c.abc i p z = t at r
    cases r with
    | f a b =>
      simp only [F,ask,Commands.call,ap.injEq] at e
      obtain ⟨⟨⟨⟨_,_⟩,rfl⟩,rfl⟩,_⟩ := e
      rw [m b,marks.mpr ((Conv.refl c.x).app (marks.mp (l a)))]
    | g | pair => cases e
  | @g d i =>
    generalize e : G c.abc i = t at r
    cases r with
    | g =>
      simp only [G,ask,Commands.call,ap.injEq] at e
      rw [c.abc.inj e.1.1.1.2]
    | f | pair => cases e
  | pair _ _ l m =>
    cases r with
    | pair a b => rw [l a,m b]

/-- The two closed samples have equal node meanings at X. That
meaning is shifted over the binders where the command is used. -/
def Sample (c : Frame) (d i : Nat) (t : T) :=
  ∃ x, Sees c d .term t (mark x) ∧ c.x ⬝ x ≈β over d (c.stream i)

def Valid (c : Frame) (a b : Env) :=
  ∀ d i, Sample c d i (a i) ∧ Sample c d i (b i)

theorem Valid.advance (h : Valid c a b) (i) (j : Sees c d .term p (mark x))
    (g : Sees c d .history q u) :
    Sees c d .history (nextF c.abc i (a i) p q) (plus (mark (c.x ⬝ x)) u) := by
  obtain ⟨y,k,e⟩ := (h d i).1
  have z : plus (mark (c.x ⬝ x)) u =
      plus (mark (c.x ⬝ y)) (plus (plus (mark (c.x ⬝ x)) (owed c d (i+1))) u) := by
    rw [marks.mpr e]
    funext f
    simp only [plus,owed]
    omega
  rw [z]
  exact .f k (.pair (.f j .g) g)

theorem Valid.refill (h : Valid c a b) (d i) :
    Sees c d .history (nextG c.abc i (b i)) (owed c d i) := by
  obtain ⟨y,k,e⟩ := (h d i).2
  have z : owed c d i =
      plus (plus (mark (c.x ⬝ y)) (owed c d (i+1))) (owed c d i) := by
    rw [marks.mpr e]
    funext f
    simp only [plus,owed]
    omega
  rw [z]
  exact .pair (.f k .g) .g

def Back (c : Frame) (d : Nat) (k : Kind) (v : Weight) (w : Bool) (q) :=
  ∃ y, Path 0 q y ∧ (w = false → q = y) ∧ Sees c d k y v

theorem Sees.restore (r : Rules c.abc a b) (h : Valid c a b) {w}
    (j : Sees c d k p u) (step : Step w p q) : Back c d k u w q := by
  induction j generalizing q with
  | atom =>
    rw [atomStill step.par]
    exact ⟨_,.nil,fun _ => rfl,.atom _⟩
  | app hp _ _ l m =>
    cases step with
    | beta => exact (hp _ (.refl _)).elim
    | app i k =>
      obtain ⟨_,p,e,j⟩ := l i
      obtain ⟨_,q,f,g⟩ := m k
      exact ⟨_,applyFree p q,fun t => congr (congrArg ap (e t)) (f t),
        .app (fun b e => hp b (i.par.conv.trans (p.conv.trans e))) j g⟩
  | abs _ l =>
    cases step with
    | abs i =>
      obtain ⟨_,p,e,j⟩ := l i
      exact ⟨_,p.abs,fun t => congrArg lam (e t),.abs j⟩
  | box _ l =>
    cases step with
    | app p q =>
      rw [tagStill p.par]
      obtain ⟨_,u,e,j⟩ := l q
      exact ⟨_,u.arg _,fun t => congrArg (ap _) (e t),.box j⟩
  | @f d i _ _ _ _ _ _ l m =>
    obtain ⟨_,_,y,k,g⟩ := splitAsk (by decide) step
    obtain ⟨_,p,e,j⟩ := l y
    obtain ⟨_,q,f,a⟩ := m k
    rcases g with rfl|⟨rfl,path⟩
    · exact ⟨_,callPath p q,fun t => congr (congrArg (F _ i) (e t)) (f t),.f j a⟩
    · exact ⟨_,joinFree path (joinFree (callPath p q) (r.f ..)),by simp,h.advance i j a⟩
  | @g d i =>
    obtain ⟨_,_,y,k,g⟩ := splitAsk (by decide) step
    cases still (p:=ident) trivial y.par
    cases still (p:=ident) trivial k.par
    rcases g with rfl|⟨rfl,path⟩
    · exact ⟨_,.nil,fun _ => rfl,.g⟩
    · exact ⟨_,joinFree path (r.g _),by simp,h.refill d i⟩
  | pair _ _ l m =>
    cases step with
    | app i k =>
      cases i with
      | app hd y =>
        rw [tagStill hd.par]
        obtain ⟨_,p,e,j⟩ := l y
        obtain ⟨_,q,f,g⟩ := m k
        exact ⟨_,applyFree (p.arg _) q,fun t => congr (congrArg Commands.pair (e t)) (f t),.pair j g⟩

theorem reflect (r : Rules c.abc a b) (h : Valid c a b)
    (i : Sees c d .term p (mark x)) (j : Sees c d .term q (mark y)) (e : p ≈β q) : x ≈β y := by
  have complete (x) : Completes (fun t => Sees c d .term t (mark x)) := by
    intro t u z v
    obtain ⟨w,g,_,l⟩ := z.restore r h (Budget.unrestricted v)
    exact ⟨w,g,l⟩
  have kept (x) : Kept (fun t => Sees c d .term t (mark x)) := by
    intro t u z v
    obtain ⟨_,_,g,l⟩ := z.restore r h v
    exact (g rfl).symm ▸ l
  obtain ⟨_,l,t⟩ := projectEqual (complete x) (complete y) (kept x) (kept y) i j e
  exact marks.mp (l.unique t)

end FrontierResearch.Hierarchy.Ground
