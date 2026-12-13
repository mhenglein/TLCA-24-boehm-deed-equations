import FrontierResearch.History

/-! Every parallel step from a canonical snapshot has a free
completion. This does not assume reflection for any stream sample. -/
namespace FrontierResearch.Commands
open T Budget Trace Diagram Observe
local infixl:72 " ⬝ " => T.ap

variable {s : Alphabet} {c : Context} {a b : Env}

theorem splitAsk {i l w x z u} (hl : l < 4) (e : Step w (ask s l i x z) u) :
    ∃ y v, Step w x y ∧ Step w z v ∧
      (u = ask s l i y v ∨ (w = true ∧ Path 0 u (answer s l i y v))) := by
  unfold ask call at e
  cases e with
  | app j h =>
    rw [still (p:=ident) trivial h.par]
    cases j with
    | app j hv =>
      cases j with
      | app j hy =>
        cases j with
        | app j hi =>
          rw [still (s.nf _) hi.par]
          cases j with
          | app j hl' =>
            rw [still ((selectors 4).nf _ hl) hl'.par]
            refine ⟨_,_,hy,hv,?_⟩
            rcases opened j with rfl|⟨rfl,path⟩
            · exact .inl rfl
            · exact .inr ⟨rfl,((((path.app _).app _).app _).app _).app _⟩

theorem callPath {z l i x x' t t'} (u : Path 0 x x') (v : Path 0 t t') :
    Path 0 (call z l i x t) (call z l i x' t') :=
  (applyFree (u.arg _) v).app _

theorem passiveStep {p q w} (h : Passive p) (e : Step w p q) : Passive q := by
  induction e <;> simp_all

theorem passivePath {n p q} (h : Passive p) (e : Path n p q) : Passive q := by
  induction e with
  | nil => exact h
  | step a _ ih => exact ih (passiveStep h a)

def Samples (c : Context) (a b : Env) :=
  ∀ d i, Has c d .datum (a i) (unit (label d (c.stream i))) ∧
    Has c d .datum (b i) (unit (label d (c.stream i)))

theorem Samples.advance (h : Samples c a b) {d x u z w} (i)
    (j : Has c d .datum x (unit u)) (g : Has c d .history z w) :
    Has c d .history (nextF c.abc i (a i) x z) (plus (unit u) w) := by
  have e : plus (unit u) w = plus (unit (label d (c.stream i)))
      (plus (plus (unit u) (debt c.stream d (i+1))) w) := by
    funext f
    simp only [plus,unit,debt]
    omega
  rw [e]
  exact .f (h d i).1 (.pair (.f j .g) g)

theorem Samples.refill (h : Samples c a b) (d i) :
    Has c d .history (nextG c.abc i (b i)) (debt c.stream d i) := by
  have e : debt c.stream d i = plus
      (plus (unit (label d (c.stream i))) (debt c.stream d (i+1))) (debt c.stream d i) := by
    funext f
    simp only [plus,unit,debt]
    omega
  rw [e]
  exact .pair (.f (h d i).2 .g) .g

def Restore (w : Bool) (c : Context) (d : Nat) (k : Kind) (q : T) (b : Weight) :=
  ∃ t, Path 0 q t ∧ (w = false → q = t) ∧ Has c d k t b

theorem keep {w d k q b} (h : Has c d k q b) : Restore w c d k q b :=
  ⟨_,.nil,fun _ => rfl,h⟩

theorem done {d k q b t} (h : Has c d k t b) (j : Path 0 q t) : Restore true c d k q b :=
  ⟨_,j,by simp,h⟩


theorem restore (r : Rules c.abc a b) (h : Samples c a b)
    {d k p v w q} (j : Has c d k p v) (step : Step w p q) : Restore w c d k q v := by
  induction j generalizing q with
  | var g => cases step; exact keep (.var g)
  | app hp _ _ l m =>
    cases step with
    | beta => exact False.elim hp
    | app i k =>
      obtain ⟨_,p,e,j⟩ := l i
      obtain ⟨_,q,f,g⟩ := m k
      exact ⟨_,applyFree p q,fun t => congr (congrArg ap (e t)) (f t),
        .app (passivePath (passiveStep hp i) p) j g⟩
  | abs ok _ l =>
    cases step with
    | abs i =>
      obtain ⟨_,p,e,j⟩ := l i
      exact ⟨_,p.abs,fun t => congrArg lam (e t),.abs ok j⟩
  | eta _ l =>
    cases step with
    | abs i =>
      obtain ⟨_,p,e,j⟩ := l i
      exact ⟨_,p.abs,fun t => congrArg lam (e t),.eta j⟩
  | w _ l =>
    obtain ⟨_,_,i,k,z⟩ := splitAsk (by decide) step
    cases still (p:=ident) trivial k.par
    obtain ⟨_,p,e,j⟩ := l i
    rcases z with rfl|⟨rfl,path⟩
    · exact ⟨_,callPath p .nil,fun t => congrArg (W _) (e t),.w j⟩
    · exact done j.bind (joinFree path (joinFree (callPath p .nil) (r.w _)))
  | atom ok g =>
    cases step with
    | app i k =>
      rw [tagStill i.par]
      exact keep (.atom ok (k.par.conv.symm.trans g))
  | key _ _ ok l m =>
    cases step with
    | app i k =>
      cases i with
      | app hd y =>
        rw [tagStill hd.par]
        obtain ⟨_,p,e,j⟩ := l y
        obtain ⟨_,q,f,g⟩ := m k
        exact ⟨_,applyFree (p.arg _) q,fun t => congr (congrArg key (e t)) (f t),.key j g ok⟩
  | @f d x u z w i _ _ l m =>
    obtain ⟨_,_,y,k,g⟩ := splitAsk (by decide) step
    obtain ⟨_,p,e,j⟩ := l y
    obtain ⟨_,q,f,a⟩ := m k
    rcases g with rfl|⟨rfl,path⟩
    · exact ⟨_,callPath p q,fun t => congr (congrArg (F _ i) (e t)) (f t),.f j a⟩
    · exact done (h.advance i j a) (joinFree path (joinFree (callPath p q) (r.f ..)))
  | @g d i =>
    obtain ⟨_,_,y,k,g⟩ := splitAsk (by decide) step
    cases still (p:=ident) trivial y.par
    cases still (p:=ident) trivial k.par
    rcases g with rfl|⟨rfl,path⟩
    · exact keep .g
    · exact done (h.refill d i) (joinFree path (r.g _))
  | pair _ _ l m =>
    cases step with
    | app i k =>
      cases i with
      | app hd y =>
        rw [tagStill hd.par]
        obtain ⟨_,p,e,j⟩ := l y
        obtain ⟨_,q,f,g⟩ := m k
        exact ⟨_,applyFree (p.arg _) q,fun t => congr (congrArg pair (e t)) (f t),.pair j g⟩

theorem conserve (r : Rules c.abc a b) (h : Samples c a b)
    {d k p q u v} (i : Has c d k p u) (j : Has c d k q v) (e : p ≈β q) : u = v := by
  let P (x : Weight) := fun t => Has c d k t x
  have complete (x) : Completes (P x) := by
    intro t u a b
    obtain ⟨v,e,_,j⟩ := restore r h a (unrestricted b)
    exact ⟨v,e,j⟩
  have kept (x) : Kept (P x) := by
    intro t u a b
    obtain ⟨v,_,e,j⟩ := restore r h a b
    exact (e rfl).symm ▸ j
  obtain ⟨_,l,y⟩ := projectEqual (complete u) (complete v) (kept u) (kept v) i j e
  exact Has.unique l y

theorem reflect (r : Rules c.abc a b) (h : Samples c a b) {p q} (x : Closed p)
    (y : Closed q) (e : state c.abc p ≈β state c.abc q) :
    feed c.residual p v ≈β feed c.residual q v := by
  have st {t} (z : Closed t) : Has c 0 .term (state c.abc t) (unit (label 0 (meaning c t))) :=
    .w (.init (.atom z (.refl _)))
  exact names.mp (v.inj (units (conserve r h (st x) (st y) e)))

end FrontierResearch.Commands
