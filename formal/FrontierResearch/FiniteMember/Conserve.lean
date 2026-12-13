import FrontierResearch.FiniteMember.Track

/-! Mark conservation. Adapt the parallel completion argument in
Commands.Conservation. The essential restriction is that both sides of
each stream equation have mark zero. Then G never incurs mark debt. -/
namespace FrontierResearch.FiniteMember
open T Commands Budget Trace Diagram Observe
local infixl:72 " ⬝ " => T.ap

variable {c : Context} {a b : Env}

def ZeroSamples (c : Context) (a b : Env) :=
  ∀ d i, Track c d .datum (a i) (unit (label d (c.stream i))) 0 ∧
    Track c d .datum (b i) (unit (label d (c.stream i))) 0

theorem ZeroSamples.advance (h : ZeroSamples c a b) {d x u z w l k} (i)
    (j : Track c d .datum x (unit u) l) (g : Track c d .history z w k) :
    Track c d .history (nextF c.abc i (a i) x z) (plus (unit u) w) (l+k) := by
  have e : plus (unit u) w = plus (unit (label d (c.stream i)))
      (plus (plus (unit u) (debt c.stream d (i+1))) w) := by
    funext f
    simp only [plus,unit,debt]
    omega
  rw [e]
  simpa only [Nat.zero_add,Nat.add_zero,nextF,H] using
    Track.f (i:=i) (h d i).1 (.pair (.f (i:=i+1) j (.g (i:=i+1))) g)

theorem ZeroSamples.refill (h : ZeroSamples c a b) (d i) :
    Track c d .history (nextG c.abc i (b i)) (debt c.stream d i) 0 := by
  have e : debt c.stream d i = plus
      (plus (unit (label d (c.stream i))) (debt c.stream d (i+1))) (debt c.stream d i) := by
    funext f
    simp only [plus,unit,debt]
    omega
  rw [e]
  exact .pair (.f (h d i).2 .g) .g

def Restored (w : Bool) (c : Context) (d : Nat) (k : Kind) (q : T) (b : Weight) (l : Nat) :=
  ∃ t, Path 0 q t ∧ (w = false → q = t) ∧ Track c d k t b l

theorem keep {w d k q b l} (h : Track c d k q b l) : Restored w c d k q b l :=
  ⟨_,.nil,fun _ => rfl,h⟩

theorem done {d k q b t l} (h : Track c d k t b l) (j : Path 0 q t) : Restored true c d k q b l :=
  ⟨_,j,by simp,h⟩


theorem restore (r : Rules c.abc a b) (h : ZeroSamples c a b)
    {d k p v w q l} (j : Track c d k p v l) (step : Step w p q) : Restored w c d k q v l := by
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
  | @f d x u _ z w _ i _ _ l m =>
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

theorem conserve (r : Rules c.abc a b) (h : ZeroSamples c a b)
    {d k p q u v l m} (i : Track c d k p u l) (j : Track c d k q v m) (e : p ≈β q) :
    u = v ∧ l = m := by
  let P (x : Weight) (z : Nat) := fun t => Track c d k t x z
  have complete (x z) : Completes (P x z) := by
    intro t u a b
    obtain ⟨v,e,_,j⟩ := restore r h a (unrestricted b)
    exact ⟨v,e,j⟩
  have kept (x z) : Kept (P x z) := by
    intro t u a b
    obtain ⟨v,_,e,j⟩ := restore r h a b
    exact (e rfl).symm ▸ j
  obtain ⟨_,l,y⟩ := projectEqual (complete u l) (complete v m) (kept u l) (kept v m) i j e
  exact Track.unique l y

theorem packetState (r : Rules c.abc a b) (h : ZeroSamples c a b)
    {p q i j} (hp : Scope c.residual p) (hq : Scope c.residual q)
    (e : state c.abc (packet c.residual i p) ≈β state c.abc (packet c.residual j q)) :
    p ≈β q ∧ i = j := by
  have st {t} (z : Scope c.residual t) (k) :
      Track c 0 .term (state c.abc (packet c.residual k t)) (unit (label 0 (name t))) k :=
    .w (.init (.atom z (.refl _)))
  obtain ⟨f,g⟩ := conserve r h (st hp i) (st hq j) e
  exact ⟨names.mp (v.inj (units f)),g⟩

end FrontierResearch.FiniteMember
