import FrontierResearch.SimpleGeneral.Displays

/-! Every passive normal context admits paired displays. Complete a partial
application only when a display is needed as data. -/
namespace FrontierResearch.SimpleGeneral
open T Trace Rows Plotkin Hierarchy
local infixl:72 " ⬝ " => T.ap

variable {d : Reader} {i n : Nat} {p q r s t u x y : T}

def Exposes (n : Nat) (p : T) := ∃ b, p ≈β wrap n b

theorem Reader.exposes (d : Reader) : Exposes 4 d.x := by
  obtain ⟨b,e⟩ := d.order
  rw [e]
  exact ⟨b,.refl _⟩

theorem Exposes.more (e : Exposes (n+1) p) (q) : Exposes n (p ⬝ q) := by
  obtain ⟨b,g⟩ := e
  have h := (g.app (.refl q)).trans (beta (wrap n b) q)
  rw [subWrap] at h
  exact ⟨_,h⟩

theorem Exposes.expand (e : Exposes (n+1) p) : p ≈β eta p := by
  obtain ⟨b,g⟩ := e
  exact g.trans ((etaLam (wrap n b)).symm.trans (etaCongr g.symm))

theorem Shows.complete (l : Exposes (n+1) p) (r : Exposes (n+1) q)
    (a : Shows d (i+1) (wk p ⬝ v 0) (wk q ⬝ v 0)) : Shows d i p q :=
  a.abs.change l.expand r.expand

theorem showZero (d : Reader) (i) : Shows d (i+1) (v 0) (v 0) :=
  (Mark.name (Nat.succ_ne_zero _).symm).showing

theorem Shows.three (a : Shows d i p q) (b : Shows d i r s) (c : Shows d i t u) :
    Shows d i (d.x ⬝ p ⬝ r ⬝ t) (d.x ⬝ q ⬝ s ⬝ u) := by
  apply Shows.complete (((d.exposes.more _).more _).more _) (((d.exposes.more _).more _).more _)
  simp only [wk,ren,fixedRen d.cx]
  exact a.shift.node b.shift c.shift (showZero ..)

theorem Shows.two (a : Shows d i p q) (b : Shows d i r s) :
    Shows d i (d.x ⬝ p ⬝ r) (d.x ⬝ q ⬝ s) := by
  apply Shows.complete ((d.exposes.more _).more _) ((d.exposes.more _).more _)
  simp only [wk,ren,fixedRen d.cx]
  exact a.shift.three b.shift (showZero ..)

theorem Shows.oneArg (a : Shows d i p q) : Shows d i (d.x ⬝ p) (d.x ⬝ q) := by
  apply Shows.complete (d.exposes.more _) (d.exposes.more _)
  simp only [wk,ren,fixedRen d.cx]
  exact a.shift.two (showZero ..)

theorem Reader.shows (d : Reader) (i) : Shows d i d.x d.x := by
  apply Shows.complete d.exposes d.exposes
  simp only [wk,fixedRen d.cx]
  exact (showZero ..).oneArg

/-- The only non-rigid operator supplied by a passive context is the
reader, with fewer than four arguments. -/
inductive Live (d : Reader) (i : Nat) : T → T → Prop
  | atom {p q r s : T} : Mark d i r s → Head r → p ≈β r → q ≈β s → Live d i p q
  | start : Live d i d.x d.x
  | one {p q : T} : Shows d i p q → Live d i (d.x ⬝ p) (d.x ⬝ q)
  | two {p q r s : T} : Shows d i p q → Shows d i r s →
      Live d i (d.x ⬝ p ⬝ r) (d.x ⬝ q ⬝ s)
  | three {p q r s t u : T} : Shows d i p q → Shows d i r s → Shows d i t u →
      Live d i (d.x ⬝ p ⬝ r ⬝ t) (d.x ⬝ q ⬝ s ⬝ u)

theorem Live.shows (a : Live d i p q) : Shows d i p q := by
  cases a with
  | atom h _ l r => exact h.showing.change l r
  | start => exact d.shows _
  | one h => exact h.oneArg
  | two h g => exact h.two g
  | three h g j => exact h.three g j

theorem Live.shift (a : Live d i p q) : Live d (i+1) (wk p) (wk q) := by
  cases a with
  | atom h l f g => exact .atom h.shift (renHead l _) (OpenLaw.wkCongr f) (OpenLaw.wkCongr g)
  | start => simp only [wk,fixedRen d.cx]; exact .start
  | one h => simp only [wk,ren,fixedRen d.cx]; exact .one h.shift
  | two h g => simp only [wk,ren,fixedRen d.cx]; exact .two h.shift g.shift
  | three h g j => simp only [wk,ren,fixedRen d.cx]; exact .three h.shift g.shift j.shift

theorem Live.apply (a : Live d i p q) (b : Shows d i r s) : Live d i (p ⬝ r) (q ⬝ s) := by
  cases a with
  | atom h l f g =>
    obtain ⟨_,_,c,x,y⟩ := b
    exact .atom (.app h l c) (headAp _ _) (f.app x) (g.app y)
  | start => exact .one b
  | one h => exact .two h b
  | two h g => exact .three h g b
  | three h g j =>
    obtain ⟨_,_,h,h₁,h₂⟩ := h
    obtain ⟨_,_,g,g₁,g₂⟩ := g
    obtain ⟨_,_,j,j₁,j₂⟩ := j
    obtain ⟨_,_,b,b₁,b₂⟩ := b
    exact .atom (.node h g j b) (headAp _ _) (callCongr h₁ g₁ j₁ b₁) (callCongr h₂ g₂ j₂ b₂)

/-- Supply a live operator exactly when the passive syntactic test
permits one. This invariant also handles contexts under binders. -/
def Ready (d : Reader) (i : Nat) (p q t : T) :=
  Shows d i p q ∧ (Head t → Live d i p q)

theorem Ready.shift (a : Ready d i p q t) :
    Ready d (i+1) (wk p) (wk q) (wk t) := by
  refine ⟨a.1.shift,fun g => (a.2 ?_).shift⟩
  rintro b rfl
  exact g _ rfl

theorem parse {σ τ φ : Env} (s : Scope n t) (h : Normal t) (g : Normal (sub φ t))
    (l : ∀ j, j < n → Ready d i (σ j) (τ j) (φ j)) :
    Ready d i (sub σ t) (sub τ t) (sub φ t) := by
  induction t generalizing n i σ τ φ with
  | v j => exact l j s
  | ap f a left right =>
    have op := (left s.1 h.2.1 g.2.1 l).2 g.1
    have val := op.apply (right s.2 h.2.2 g.2.2 l).1
    exact ⟨val.shows,fun _ => val⟩
  | lam b ih =>
    refine ⟨?_,fun f => (f _ rfl).elim⟩
    apply Shows.abs
    apply (ih (n:=n+1) (σ:=ext σ) (τ:=ext τ) (φ:=ext φ) s h g ?_).1
    intro j m
    cases j with
    | zero =>
      exact ⟨showZero ..,fun _ => .atom (.name (Nat.succ_ne_zero _).symm)
        (headV _) (.refl _) (.refl _)⟩
    | succ j => exact (l j (Nat.lt_of_succ_lt_succ m)).shift

theorem Reader.context (d : Reader) (h : Contexts.Passive 3 1 t) :
    Shows d 0 (Contexts.eval t d.x (eta (v 0)) (v 0 ⬝ ident))
      (Contexts.eval t d.x (eta (v 0)) (v 1)) := by
  refine (parse (d:=d) (i:=0) (σ:=Contexts.tripleEnv d.x (eta (v 0)) (v 0 ⬝ ident))
      (τ:=Contexts.tripleEnv d.x (eta (v 0)) (v 1)) h.1 h.2.1 h.2.2 ?_).1
  apply Contexts.three
  · exact ⟨Mark.signal.showing,fun _ => .atom .signal (headAp _ _) (.refl _) (.refl _)⟩
  · refine ⟨?_,fun g => (g (v 0) rfl).elim⟩
    exact (Mark.abs (.use (.name (Nat.succ_ne_zero _).symm) (headV _))).showing
  · exact ⟨d.shows _,fun _ => .start⟩

end FrontierResearch.SimpleGeneral
