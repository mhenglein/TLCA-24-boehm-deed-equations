import FrontierResearch.Hierarchy.PointReverse

/-! The open switch law itself guarantees the two leading
abstractions used by the parse. No Simple hypothesis is needed. -/
namespace FrontierResearch.Hierarchy.Rotation
open T Rows Plotkin Trace
local infixl:72 " ⬝ " => T.ap

variable {a p q x y : T} {n : Nat} {σ τ : Env}

theorem rigidAfter (h : Rigid p) (r : ∀ i, Rigid (σ i)) : Rigid (sub σ p) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,xs,e⟩ := Probe.changes h bad
  have j := e.inst σ
  rw [Probe.stackMap] at j
  exact bad (Probe.transport j (Probe.stackRigid (r i) _))

theorem second (c : Closed a) (h : Law a) : ∃ b, a ⬝ v 0 ≈β lam b := by
  apply Classical.byContradiction
  intro no
  have r : Rigid (a ⬝ v 0) := fun b e => no ⟨b,e⟩
  have j : Rigid (a ⬝ (a ⬝ v 0 ⬝ ident)) := by
    have d := rigidAfter (σ:=one (a ⬝ v 0 ⬝ ident)) r (by
      intro i
      cases i with
      | zero => exact rigidApp r _
      | succ => exact rigidVar _)
    rwa [sub,fixed c] at d
  exact apartIL (cancel j j (h _)).2

structure Solution (a : T) : Prop where
  closed : Closed a
  law : Law a

theorem Solution.etaFirst (h : Solution a) : a ≈β eta a := by
  obtain ⟨_,e⟩ := second h.closed h.law
  have l : ∃ p, a ≈β lam p := by
    apply Classical.byContradiction
    intro no
    exact rigidApp (show Rigid a from fun b g => no ⟨b,g⟩) _ _ e
  exact Reuse.expand l.choose_spec

theorem Solution.etaNext (h : Solution a) (x) : a ⬝ x ≈β eta (a ⬝ x) := by
  obtain ⟨_,e⟩ := second h.closed h.law
  have k := e.inst (one x)
  rw [sub,fixed h.closed,sub] at k
  exact Reuse.expand k

def Fits (a p x) := ∃ n y, Display a n p y ∧ x ≈β y

theorem Fits.shift (h : Fits a p x) (c : Closed a) : Fits a (wk p) (wk x) := by
  obtain ⟨_,_,g,e⟩ := h
  exact ⟨_,_,g.rename c _,e.map wk fun j => j.rename _⟩

theorem Fits.abs (h : Fits a p x) : Fits a (lam p) (lam x) := by
  obtain ⟨_,_,g,e⟩ := h
  exact ⟨_,_,.abs g,e.abs⟩

theorem Fits.apply (h : Fits a p x) (k : Fits a q y) (j : Head p) : Fits a (p ⬝ q) (x ⬝ y) := by
  obtain ⟨_,_,g,e⟩ := h
  obtain ⟨_,_,r,b⟩ := k
  exact ⟨_,_,.app j g r,e.app b⟩

theorem Fits.pair (h : Fits a p x) (k : Fits a q y) :
    Fits a (node p q) (a ⬝ x ⬝ y) := by
  obtain ⟨_,_,g,e⟩ := h
  obtain ⟨_,_,r,b⟩ := k
  exact ⟨_,_,.node g r,((Conv.refl _).app e).app b⟩

theorem Fits.adjust (h : Fits a p x) (e : y ≈β x) : Fits a p y := by
  obtain ⟨_,_,g,j⟩ := h
  exact ⟨_,_,g,e.trans j⟩

theorem nameFits (a i) : Fits a (v i) (v i) := ⟨_,_,.name i,.refl _⟩

theorem partialFits (h : Solution a) (k : Fits a p x) : Fits a (partialCall p) (a ⬝ x) := by
  have e := h.etaNext x
  unfold eta wk at e
  rw [ren,fixedRen h.closed] at e
  exact ((k.shift h.closed).pair (nameFits _ _)).abs.adjust e

inductive Live (a : T) : T → T → Prop where
  | atom {p x : T} : Fits a p x → Head p → Live a p x
  | base : Live a reader a
  | one {p x : T} : Fits a p x → Live a (partialCall p) (a ⬝ x)

theorem Live.fits (h : Solution a) (k : Live a p x) : Fits a p x := by
  cases k with
  | atom f _ => exact f
  | base =>
    have e := h.etaFirst
    unfold eta wk at e
    rw [fixedRen h.closed] at e
    exact (partialFits h (nameFits _ 0)).abs.adjust e
  | one f => exact partialFits h f

theorem Live.apply (k : Live a p x) (d : Fits a q y) :
    ∃ t, Live a t (x ⬝ y) ∧ p ⬝ q ≈β t := by
  cases k with
  | atom f j => exact ⟨_,.atom (f.apply d j) (by simp [Head]),.refl _⟩
  | base => exact ⟨_,.one d,once _⟩
  | one f => exact ⟨_,.atom (f.pair d) (by simp [Head,node,sealedPair,roll,call]),twice ..⟩

def Entry (a p x : T) := (∃ i, p = v i ∧ x = v i) ∨ p = reader ∧ x = a

theorem parse (h : Solution a) (s : Scope n p) (u : Normal p)
    (k : ∀ i, i < n → Entry a (σ i) (τ i)) :
    ∃ t, Fits a t (sub τ p) ∧ sub σ p ≈β t ∧ (Head p → Live a t (sub τ p)) := by
  induction p generalizing n σ τ with
  | v i =>
    have l : Live a (σ i) (τ i) := by
      rcases k _ s with ⟨j,e,f⟩|⟨e,f⟩
      · rw [e,f]; exact .atom (nameFits ..) (by simp [Head])
      · rw [e,f]; exact .base
    exact ⟨_,l.fits h,.refl _,fun _ => l⟩
  | ap f b left right =>
    obtain ⟨_,_,e,l⟩ := left s.1 u.2.1 k
    obtain ⟨_,d,g,_⟩ := right s.2 u.2.2 k
    obtain ⟨_,j,t⟩ := (l u.1).apply d
    exact ⟨_,j.fits h,(e.app g).trans t,fun _ => j⟩
  | lam p ih =>
    have up (i) (j : i < n+1) : Entry a (ext σ i) (ext τ i) := by
      cases i with
      | zero => exact .inl ⟨0,rfl,rfl⟩
      | succ i =>
        rcases k i (by omega) with ⟨b,e,f⟩|⟨e,f⟩
        · rw [ext,ext,e,f]; exact .inl ⟨_,rfl,rfl⟩
        · rw [ext,ext,e,f,fixedRen readerClosed,fixedRen h.closed]; exact .inr ⟨rfl,rfl⟩
    obtain ⟨_,d,g,_⟩ := ih s u up
    exact ⟨_,d.abs,g.abs,fun j => (j _ rfl).elim⟩

end FrontierResearch.Hierarchy.Rotation
