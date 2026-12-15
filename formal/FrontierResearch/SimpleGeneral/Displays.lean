import FrontierResearch.SimpleGeneral.Reader

/-! Displays with one distinguished free name. Only the marked
atom u I changes, to w. Every other first argument of u is neutral. -/
namespace FrontierResearch.SimpleGeneral
open T Trace Rows Plotkin Hierarchy
local infixl:72 " ⬝ " => T.ap

open Hierarchy.Quotient (rigidTag notLoopApp)
open Hierarchy.Layer

/-- The first index is u. Its successor is w. Local names precede
both indices. The two terms use the same concrete closed reader. -/
inductive Mark (d : Reader) : Nat → T → T → Prop
  | name {i j} : j ≠ i → Mark d i (v j) (v j)
  | signal {i} : Mark d i (v i ⬝ ident) (v (i+1))
  | use {i p q} : Mark d i p q → Head p → Mark d i (v i ⬝ p) (v i ⬝ q)
  | abs {i p q} : Mark d (i+1) p q → Mark d i (lam p) (lam q)
  | app {i p q r s} : Mark d i p q → Head p → Mark d i r s → Mark d i (p ⬝ r) (q ⬝ s)
  | node {i q q' k k' p p' t t'} : Mark d i q q' → Mark d i k k' →
      Mark d i p p' → Mark d i t t' →
      Mark d i (call d.x q k p t) (call d.x q' k' p' t')

/-- A pair with displayed representatives on the two sides. -/
def Shows (d : Reader) (i : Nat) (x y) :=
  ∃ p q, Mark d i p q ∧ x ≈β p ∧ y ≈β q

variable {d : Reader} {i j n : Nat} {p q r s t u x y : T}

theorem subCall (d : Reader) (σ q k p t) : sub σ (call d.x q k p t) =
    call d.x (sub σ q) (sub σ k) (sub σ p) (sub σ t) := by
  simp only [call,sub,fixed d.cx]

theorem callCongr {a q' k k' p' t'} (h : q ≈β q') (g : k ≈β k')
    (l : p ≈β p') (f : t ≈β t') : call a q k p t ≈β call a q' k' p' t' :=
  ((((Conv.refl _).app h).app g).app l).app f

theorem Reader.compare (d : Reader) {q' k k' p' t'}
    (e : call d.x q k p t ≈β call d.x q' k' p' t') :
    q ≈β q' ∧ k ≈β k' ∧ p ≈β p' ∧
    (t ≈β t' ∨ Allows d.h q k p ∧ Merge.Across ident (lam ident) t t') := by
  obtain ⟨a,b,c⟩ := d.params e
  exact ⟨a,b,c,(d.last ..).mp
    (e.trans (callCongr a.symm b.symm c.symm (.refl _)))⟩

theorem headAp (p q) : Head (p ⬝ q) := by simp [Head]
theorem headV (i) : Head (v i) := by simp [Head]

theorem Mark.right (a : Mark d i p q) (h : Head p) : Head q := by
  cases a with
  | abs => exact (h _ rfl).elim
  | name | signal => exact headV _
  | use | app | node => exact headAp _ _

theorem Mark.rigid (a : Mark d i p q) (h : Head p) : Rigid p := by
  induction a with
  | name => exact rigidVar _
  | signal | use => exact rigidApp (rigidVar _) _
  | abs => exact (h _ rfl).elim
  | app _ j _ ih => exact rigidApp (ih j) _
  | node => exact d.rigid _ _ _ _

theorem Mark.noLoop (a : Mark d i p q) : ¬ p ≈β loop := by
  intro e
  cases a with
  | name => exact Reuse.closedVar (tagClosed 0).1 rigidLoop e.symm
  | signal | use => exact notLoopApp (rigidVar _) e
  | abs => exact rigidLoop _ e.symm
  | app f h _ => exact notLoopApp (f.rigid h) e
  | @node _ q _ k _ p _ t _ =>
    obtain ⟨_,l⟩ := d.tagAt q k p t
    exact notLoopApp (rigidTag _) (l.symm.trans e)

theorem Mark.noTag (a : Mark d i p q) (n) : ¬ p ≈β tag n := by
  intro e
  cases a with
  | name => exact Reuse.appVar rigidLoop e.symm
  | signal | use =>
    exact Reuse.closedVar (tagClosed 0).1 rigidLoop
      (cancel (rigidVar _) rigidLoop e).1.symm
  | abs => exact rigidTag _ _ e.symm
  | app f h _ => exact f.noLoop (cancel (f.rigid h) rigidLoop e).1
  | @node _ q _ k _ p _ t _ =>
    obtain ⟨_,l⟩ := d.tagAt q k p t
    exact notLoopApp rigidLoop (cancel (rigidTag _) rigidLoop (l.symm.trans e)).1

theorem Mark.eqVar (a : Mark d i p q) (e : p ≈β v j) : p = v j ∧ q = v j ∧ j ≠ i := by
  cases a with
  | name h =>
    have g := uniqueNF (p:=v _) (q:=v _) trivial trivial e
    exact ⟨g,g,by cases g; exact h⟩
  | signal | use => exact (Reuse.appVar (rigidVar _) e).elim
  | abs => exact (rigidVar _ _ e.symm).elim
  | app f h _ => exact (Reuse.appVar (f.rigid h) e).elim
  | @node _ q _ k _ p _ t _ =>
    obtain ⟨_,l⟩ := d.tagAt q k p t
    exact (Reuse.appVar (rigidTag _) (l.symm.trans e)).elim

theorem Mark.eqLam (a : Mark d i p q) (e : p ≈β lam t) :
    ∃ x y, p = lam x ∧ q = lam y ∧ Mark d (i+1) x y ∧ x ≈β t := by
  cases a with
  | abs j => exact ⟨_,_,rfl,rfl,j,(wrap_iff 1 _ _).mp e⟩
  | name => exact (rigidVar _ _ e).elim
  | signal | use => exact (rigidApp (rigidVar _) _ _ e).elim
  | app f h _ => exact (rigidApp (f.rigid h) _ _ e).elim
  | node => exact (d.rigid _ _ _ _ _ e).elim

theorem Mark.eqI (a : Mark d i p q) (e : p ≈β ident) : p = ident ∧ q = ident := by
  obtain ⟨_,_,rfl,rfl,f,g⟩ := a.eqLam e
  obtain ⟨rfl,rfl,_⟩ := f.eqVar g
  exact ⟨rfl,rfl⟩

theorem Mark.eqL (a : Mark d i p q) (e : p ≈β lam ident) :
    p = lam ident ∧ q = lam ident := by
  obtain ⟨_,_,rfl,rfl,f,g⟩ := a.eqLam e
  obtain ⟨rfl,rfl⟩ := f.eqI g
  exact ⟨rfl,rfl⟩

theorem Mark.rename (a : Mark d i p q) {f : Nat → Nat}
    (high : Higher i j f) (lo : ∀ l, l < i → f l < j) :
    Mark d j (ren f p) (ren f q) := by
  induction a generalizing j f with
  | @name n k h =>
    apply Mark.name
    by_cases l : k < n
    · exact Nat.ne_of_lt (lo k l)
    · have t := high (k-n)
      rw [Nat.sub_add_cancel (by omega)] at t
      omega
  | signal =>
    simp only [ren,high.atMark,high.next.atMark,fixedRen DeedProbe.safeI.1]
    exact .signal
  | use _ h ih =>
    simp only [ren,high.atMark]
    exact .use (ih high lo) (renHead h f)
  | abs _ ih =>
    apply Mark.abs
    apply ih high.more
    intro k h
    cases k with
    | zero => exact Nat.zero_lt_succ _
    | succ k => exact Nat.succ_lt_succ (lo k (Nat.lt_of_succ_lt_succ h))
  | app _ h _ l r => exact .app (l high lo) (renHead h f) (r high lo)
  | node _ _ _ _ g h l r =>
    simp only [call,ren,fixedRen d.cx]
    exact .node (g high lo) (h high lo) (l high lo) (r high lo)

theorem Mark.shift (a : Mark d i p q) : Mark d (i+1) (wk p) (wk q) :=
  a.rename (higherSucc _) (fun _ h => Nat.succ_lt_succ h)

theorem Mark.pair (a : Mark d i p q) (b : Mark d i r s) :
    Mark d i (Plotkin.pair p r) (Plotkin.pair q s) :=
  .abs (.app (.app (.name (Nat.succ_ne_zero _).symm) (headV _) a.shift)
    (headAp _ _) b.shift)

theorem markI (d : Reader) (i) : Mark d i ident ident :=
  .abs (.name (Nat.succ_ne_zero _).symm)

theorem markL (d : Reader) (i) : Mark d i (lam ident) (lam ident) :=
  .abs (markI ..)

theorem Mark.showing (a : Mark d i p q) : Shows d i p q :=
  ⟨_,_,a,.refl _,.refl _⟩

theorem Shows.change (a : Shows d i p q) (f : r ≈β p) (g : s ≈β q) : Shows d i r s := by
  obtain ⟨_,_,j,k,l⟩ := a
  exact ⟨_,_,j,f.trans k,g.trans l⟩

theorem Shows.abs (a : Shows d (i+1) p q) : Shows d i (lam p) (lam q) := by
  obtain ⟨_,_,j,k,l⟩ := a
  exact ⟨_,_,j.abs,k.abs,l.abs⟩

theorem Shows.shift (a : Shows d i p q) : Shows d (i+1) (wk p) (wk q) := by
  obtain ⟨_,_,j,k,l⟩ := a
  exact ⟨_,_,j.shift,OpenLaw.wkCongr k,OpenLaw.wkCongr l⟩

theorem Shows.node {a b f g} (j : Shows d i p q) (k : Shows d i r s)
    (l : Shows d i a b) (t : Shows d i f g) :
    Shows d i (call d.x p r a f) (call d.x q s b g) := by
  obtain ⟨_,_,j,j₁,j₂⟩ := j
  obtain ⟨_,_,k,k₁,k₂⟩ := k
  obtain ⟨_,_,l,l₁,l₂⟩ := l
  obtain ⟨_,_,t,t₁,t₂⟩ := t
  exact ⟨_,_,.node j k l t,callCongr j₁ k₁ l₁ t₁,callCongr j₂ k₂ l₂ t₂⟩

/-- Apply a display to a fresh variable. The mark cannot supply a
new abstraction. Recover the instance at any later substitution. -/
theorem Mark.fresh (a : Mark d i p q) :
    ∃ r s, Mark d (i+1) r s ∧
      ∀ x, p ⬝ x ≈β sub (one x) r ∧ q ⬝ x ≈β sub (one x) s := by
  by_cases h : Head p
  · refine ⟨_,_,.app a.shift (renHead h _) (.name (Nat.succ_ne_zero _).symm),?_⟩
    intro x
    simp only [sub,dropWk]
    exact ⟨.refl _,.refl _⟩
  · have l : ∃ t, p = lam t := by
      exact Classical.byContradiction fun n => h (fun b g => n ⟨b,g⟩)
    obtain ⟨_,rfl⟩ := l
    obtain ⟨_,_,g,rfl,j,_⟩ := a.eqLam (.refl _)
    cases g
    exact ⟨_,_,j,fun _ => ⟨beta ..,beta ..⟩⟩

theorem twoInst (t x y) :
    sub (one x) (sub (one (wk y)) t) = sub (push y (one x)) t := by
  rw [subSub]
  exact congrArg (fun σ => sub σ t) (funext (fun i => by
    cases i with
    | zero => exact dropWk ..
    | succ i => rfl))

theorem Mark.openTwo (a : Mark d i p q) :
    ∃ r s, Mark d (i+2) r s ∧ ∀ x y,
      p ⬝ x ⬝ y ≈β sub (push y (one x)) r ∧ q ⬝ x ⬝ y ≈β sub (push y (one x)) s := by
  obtain ⟨_,_,b,h⟩ := a.fresh
  obtain ⟨_,_,c,g⟩ := b.fresh
  refine ⟨_,_,c,fun x y => ?_⟩
  obtain ⟨u,w⟩ := g (wk y)
  have l := u.inst (one x)
  have m := w.inst (one x)
  rw [sub,dropWk,twoInst] at l m
  exact ⟨((h x).1.app (.refl _)).trans l,((h x).2.app (.refl _)).trans m⟩

end FrontierResearch.SimpleGeneral
