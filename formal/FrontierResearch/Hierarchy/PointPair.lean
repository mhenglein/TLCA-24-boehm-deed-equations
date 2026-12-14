import FrontierResearch.Hierarchy.PointTree

/-! Simultaneous treatment of any finite list of trees. Index zero
of each context holds the candidate. The remaining slots are data.
Scope is imposed on both sides before taking β-conversions. -/
namespace FrontierResearch.Hierarchy.Fork
open T Trace Plotkin Contexts Terminal Interpolate
local infixl:72 " ⬝ " => T.ap

inductive Part (n : Nat) (ρ : Cast) : T → T → Prop where
  | name {i j} : ρ i = .name j → Part n ρ (v i) (v j)
  | tree {m} {t : Tree} : t.width ≤ m → ρ n = .target →
      Part n ρ (Tree.raw n m t) (Tree.fresh n m t)

variable {n k m : Nat} {p q x : T} {ρ : Cast} {σ τ : Env}

theorem Part.up (h : Part n ρ p q) : Part (n+1) (castUp ρ) (wk p) (wk q) := by
  cases h with
  | name e => exact .name (by simp [castUp,e,Role.shift])
  | tree b e =>
    rw [Tree.raw,Tree.wireRise b,Tree.fresh,Tree.wireRise b]
    exact .tree b (by simp [castUp,e,Role.shift])

theorem partSub (a : Scope k p) (b : ∀ i, i < k → Part n ρ (σ i) (τ i)) :
    route n ρ (sub σ p) = sub τ p ∧ bare ρ (sub σ p) = false := by
  induction p generalizing k n ρ σ τ with
  | v i =>
    simp only [sub]
    generalize he : σ i = u
    generalize hg : τ i = w
    have z := b i a
    rw [he,hg] at z
    cases z with
    | name e => exact (Piece.name e).evaluate
    | tree h e => exact ⟨Tree.move h e,(Tree.clear e ..).1⟩
  | ap _ _ l r =>
    rw [sub,sub,Tree.routeApp _ _ _ _ (l a.1 b).2,(l a.1 b).1,(r a.2 b).1]
    exact ⟨rfl,rfl⟩
  | lam p ih =>
    have y : ∀ i, i < k+1 → Part (n+1) (castUp ρ) (ext σ i) (ext τ i) := by
      intro i hi
      cases i with
      | zero => exact .name rfl
      | succ i => exact (b i (by omega)).up
    exact ⟨congrArg lam (ih a y).1,rfl⟩

theorem Read.context (a : Scope k p) (b : ∀ i, i < k → Read n (σ i) (τ i)) :
    Read n (sub σ p) (sub τ p) := by
  induction p generalizing k n σ τ with
  | v i => exact b i a
  | ap _ _ l r => exact .app (l a.1 b) (r a.2 b)
  | lam _ ih =>
    apply Read.abs
    apply ih a
    intro i hi
    cases i with
    | zero => exact .name (by simp [Ordinary])
    | succ i => exact (b i (by omega)).rise

def DataSide (n : Nat) (p : T) :=
  Scope (n+1) p ∧ Normal p ∧ Normal (sub (push (v 0) (fun _ => ident)) p)

def sideAt (p x : T) (a : Env) := sub (push x a) p
def FitsList (n m : Nat) (u : Nat → Tree) := ∀ i, i < n → (u i).width ≤ m
def insertTrees (p m) (u : Nat → Tree) := sideAt p (v 1) (fun i => Tree.raw 0 m (u i))

variable {u : Nat → Tree}

theorem DataSide.ready (a : DataSide n p) (b : FitsList n m u) :
    Scope 2 (insertTrees p m u) ∧ Normal (insertTrees p m u) := by
  constructor
  · apply scopeSub a.1
    intro i hi
    cases i with
    | zero => exact Nat.lt_succ_self _
    | succ i => exact Diagram.widen (Tree.well (b i (by omega)) 0).1 (by decide)
  · apply normalTransfer a.1 a.2.2
    intro i hi
    cases i with
    | zero => exact ⟨trivial,fun _ => by simp [push,Head]⟩
    | succ i => exact ⟨(Tree.well (b i (by omega)) 0).2,fun h => (h _ rfl).elim⟩

theorem atKeys (a : Scope (n+1) p) (b : FitsList n m u) (x) :
    sideAt p x (fun i => (u i).applyTo (Tree.key 0 m)) ≈β original x (insertTrees p m u) := by
  rw [original,useTwo,insertTrees,sideAt,sideAt,subSub]
  apply subCongr a
  intro i hi
  cases i with
  | zero => exact .refl _
  | succ i =>
    have y := Tree.same (b i (by omega)) 0
    have g : ∀ (t : T), Scope 1 t → sub (push (v 0) (one x)) t = t := by
      intro t h
      apply Eq.trans (agree h (q:=v) ?_) (subId t)
      intro i hi
      rw [show i = 0 by omega]; rfl
    rw [push,push,g _ (Tree.well (b i (by omega)) 0).1]
    exact y

def signalEnv := push (v 0) (one (lam (lam (v 3))))
def decoded (p x m) (u : Nat → Tree) := sideAt p x (fun i => Tree.showTree 0 m (u i))

theorem decodedSide (a : Scope (n+1) p) (b : FitsList n m u) (cx : Closed x) :
    ∃ r, sub signalEnv (divided x (insertTrees p m u)) ≈β r ∧ Read 0 r (decoded p x m u) := by
  let s := push (v 1) (fun i => Tree.raw 0 m (u i))
  let t := push (v 3) (fun i => Tree.fresh 0 m (u i))
  let a' := fun i => Tree.wire 0 m (v 1) (u i)
  have g : ∀ i, i < n+1 → Part 0 initial (s i) (t i) := by
    intro i hi
    cases i with
    | zero => exact .name rfl
    | succ i => exact .tree (b i (by omega)) rfl
  refine ⟨sideAt p x a',?_,?_⟩
  · change sub signalEnv (sub (after x) (route 0 initial (sub s p))) ≈β _
    rw [(partSub a g).1,subSub,subSub]
    apply subCongr a
    intro i hi
    cases i with
    | zero =>
      change sub signalEnv (wk x) ≈β x
      rw [wk,fixedRen cx,fixed cx]
      exact .refl _
    | succ i =>
      let r := fun i => sub signalEnv (after x i)
      apply Tree.wireSub (n:=0) (σ:=r) (b i (by omega)) rfl
      exact full 2 (v 3) (fun _ => ident)
  · apply Read.context a
    intro i hi
    cases i with
    | zero => exact .plain cx
    | succ i => exact Tree.interpret (b i (by omega)) _

theorem paired (cx : Closed x) (h : Simple x) (a : DataSide n p) (b : DataSide n q)
    (d : FitsList n m u)
    (e : sideAt p x (fun i => (u i).applyTo (Tree.key 0 m)) ≈β
      sideAt q x (fun i => (u i).applyTo (Tree.key 0 m))) :
    decoded p x m u ≈β decoded q x m u := by
  have j := split cx h _ _ (a.ready d).1 (b.ready d).1 (a.ready d).2 (b.ready d).2
    ((atKeys a.1 d x).symm.trans (e.trans (atKeys b.1 d x)))
  obtain ⟨_,c,f⟩ := decodedSide a.1 d cx
  obtain ⟨_,g,r⟩ := decodedSide b.1 d cx
  exact f.reflect r (c.symm.trans ((j.inst _).trans g))

end FrontierResearch.Hierarchy.Fork
