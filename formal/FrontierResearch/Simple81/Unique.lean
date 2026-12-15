import FrontierResearch.Simple81.Reading

/-! No raw parse can mistake an internal computation for the loop
token. Track the leftmost name through applications and binders. -/
namespace FrontierResearch.Simple81
open T Trace Plotkin
local infixl:72 " ⬝ " => T.ap

variable {Γ Λ : Ctx} {b c p x y : T} {k : Kind}

/-- The left path meets Ω or ends in a free small variable. -/
def front (Γ : Ctx) : T → Prop
  | v i => Γ i = .small
  | lam t => front (enter Γ .data) t
  | ap f a => (f = delta ∧ a = delta) ∨ front Γ f

theorem Read.front (h : Read Γ b .small p x) : Simple81.front Γ p := by
  generalize e : Kind.small = k at h
  induction h with
  | @name Γ b k i g =>
    subst k
    simp only [Simple81.front]
    cases a : Γ i <;> simp_all [Role.kind]
  | token => exact Or.inl ⟨rfl,rfl⟩
  | ap _ _ ih _ => exact Or.inr (ih rfl)
  | abs _ ih => exact ih rfl
  | _ => cases e

theorem Read.noFnVar {i} (h : Read Γ b .fn (v i) x) : False := by
  cases h with
  | name _ e => cases a : Γ i <;> simp_all [Role.kind]

theorem Read.noSelf {i} (h : Read Γ b .obj (v i ⬝ v i) x) : False := by
  cases h with
  | run g _ => exact g.noFnVar

theorem Read.noDelta (h : Read Γ b .small delta x) : False := by
  have j := h.front
  simp [Simple81.front,delta,enter] at j

theorem Read.objDelta (h : Read Γ b .obj p x) : p ≠ delta := by
  intro e; subst p; cases h

theorem Read.fnDelta (h : Read Γ b .fn p x) : p ≠ delta := by
  intro e; subst p; cases h with
  | fn a => exact a.noSelf

theorem Read.noKonst (h : Read Γ b .fn konst x) : False := by
  cases h with | fn a => cases a

theorem Read.noSecond (h : Read Γ b .fn second x) : False := by
  cases h with | fn a => cases a

theorem Read.away (h : Read Γ b k p x) (ok : k = .obj ∨ k = .fn)
    (a : ∀ i, Γ i = .obj → Λ i ≠ .small) : ¬ Simple81.front Λ p := by
  induction h generalizing Λ with
  | @name Γ b k i g =>
    apply a
    subst k
    cases e : Γ i <;> simp_all [Role.kind]
  | run g _ l _ =>
    exact fun e => e.elim (fun d => g.fnDelta d.1) (l (.inr rfl) a)
  | pair => simp [Simple81.front,Plotkin.pair,delta,enter]
  | box => simp [Simple81.front,Simple81.box,dispatch,delta,enter]
  | supply h _ l _ =>
    rintro (⟨e,_⟩|e)
    · cases e; exact h.noSelf
    · refine l (.inl rfl) (Λ := enter Λ .data) ?_ e
      intro i; cases i
      · simp [enter]
      · exact a _
  | fn _ l =>
    apply l (.inl rfl) (Λ := enter Λ .data)
    intro i; cases i
    · simp [enter]
    · exact a _
  | method h l => exact fun e => e.elim (fun d => h.objDelta d.1) (l (.inl rfl) a)
  | skip => simp [Simple81.front,second,delta,enter]
  | take => simp [Simple81.front,ident,delta,enter]
  | _ => simp at ok

theorem wkInj {r t} (h : wk r = wk t) : r = t := by
  rw [← dropWk ident r,← dropWk ident t,h]

theorem Read.promote (h : Read (enter Γ .data) (wk b) .small p x) :
    Read (enter Γ .small) (wk b) .data p x := by
  have e : ReadsEnv (enter Γ .data) (enter Γ .small) (wk b) v v := by
    intro i; cases i with
    | zero => exact .data (.name _ rfl)
    | succ => exact .name _ rfl
  simpa using (h.inst e (subId _)).data

def Aligned (Γ Λ : Ctx) := ∀ i, Γ i = .obj ↔ Λ i = .obj

theorem Aligned.under (a : Aligned Γ Λ) {u w}
    (j : u = Role.obj ↔ w = Role.obj) : Aligned (enter Γ u) (enter Λ w) := by
  intro i; cases i with
  | zero => exact j
  | succ => exact a _

theorem Aligned.separate (a : Aligned Γ Λ) (h : Read Γ b .obj p x)
    (g : Read Λ c .small p y) : False :=
  h.away (.inl rfl) (fun i e => by rw [(a i).mp e]; simp) g.front

theorem Aligned.symm (a : Aligned Γ Λ) : Aligned Λ Γ := fun i => (a i).symm

/-- Compare two readings of the same syntax. In the small case
also compare against any general-data reading. -/
def Agrees (Γ : Ctx) (b : T) (k : Kind) (p x : T) :=
  (∀ {y}, Read Γ b k p y → x ≈β y) ∧
  (k = .small → ∀ {y}, Read Γ b .data p y → x ≈β y)

theorem agreesBase (d : k ≠ .small) (h : ∀ {y}, Read Γ b k p y → x ≈β y) :
    Agrees Γ b k p x := ⟨h,fun e => (d e).elim⟩

theorem Read.agrees (a : Read Γ b k p x) (m : Aligned Γ Λ) : Agrees Λ b k p x := by
  induction a generalizing Λ with
  | name i g =>
    have n {Γ b i k y} (h : Read Γ b k (v i) y) : v i ≈β y := by
      cases h with
      | name => exact .refl _
      | data j => cases j; exact .refl _
    exact ⟨fun h => n h,fun _ {_} h => n h⟩
  | token =>
    have u {b Γ y} (h : Read Γ b .small loop y) : b ≈β y := by
      cases h with
      | token => exact .refl _
      | ap f _ => exact f.noDelta.elim
    refine ⟨fun h => u h,?_⟩
    intro _ y h
    generalize eq : loop = t at h
    cases h with
    | data g => subst t; exact u g
    | keep _ j => cases T.ap.inj eq |>.2; exact j.fnDelta rfl |>.elim
    | _ => cases eq
  | @ap Γ b p q x y a _ l r =>
    specialize l m
    specialize r m
    have u {z} (h : Read Λ b .small (p ⬝ q) z) : x ⬝ y ≈β z := by
      cases h with
      | ap f w => exact (l.1 f).app (r.1 w)
      | token => exact a.noDelta.elim
    refine ⟨fun h => u h,?_⟩
    intro _ z h
    cases h with
    | data g => exact u g
    | raw j => exact (m.symm.separate j a).elim
    | pick =>
      have e := a.front
      simp [Simple81.front,konst,delta,enter] at e
    | keep j _ =>
      have e := l.2 rfl (.lam (j.lift .small))
      exact (e.app (.refl _)).trans ((beta ..).trans (by rw [dropWk]; exact .refl _))
  | abs _ ih =>
    refine ⟨?_,?_⟩
    · intro y h; cases h with | abs g => exact ((ih (m.under Iff.rfl)).1 g).abs
    · intro _ y h
      cases h with
      | data j => cases j with | abs g => exact ((ih (m.under Iff.rfl)).1 g).abs
      | lam j => exact ((ih (m.under (by simp))).2 rfl j).abs
  | data _ ih => exact agreesBase (by simp) (fun h => (ih m).2 rfl h)
  | lam _ ih =>
    apply agreesBase (by simp)
    intro y h
    cases h with
    | data j => cases j with | abs g => exact ((ih (m.under Iff.rfl)).1 g.promote).abs
    | lam j => exact ((ih (m.under Iff.rfl)).1 j).abs
  | raw a ih =>
    apply agreesBase (by simp)
    intro y h
    cases h with
    | raw j => exact (ih m).1 j
    | data j => cases j with | ap g _ => exact (m.separate a g).elim
    | pick _ g | keep _ g => exact g.noKonst.elim
  | pick _ d ih _ =>
    apply agreesBase (by simp)
    intro y h
    cases h with
    | raw => exact d.noKonst.elim
    | pick a _ => exact (ih m).1 a
    | data j => have e := j.front; simp [Simple81.front,konst,delta,enter] at e
  | @keep Γ b r g x y _ hd ih _ =>
    apply agreesBase (by simp)
    intro z h
    generalize e : (T.lam (wk r) ⬝ g) = t at h
    cases h with
    | keep a _ =>
      cases wkInj (T.lam.inj (T.ap.inj e).1)
      exact (ih m).1 a
    | raw => cases (T.ap.inj e).2; exact hd.noKonst.elim
    | data j =>
      cases j with
      | token => exact (hd.fnDelta (T.ap.inj e).2).elim
      | ap f arg =>
        cases e
        cases f with
        | abs h =>
          have v := (h.plug arg).data
          rw [dropWk] at v
          exact ((ih m).1 v).trans (beta ..).symm
      | _ => cases e
    | _ => cases e
  | run _ p l r =>
    apply agreesBase (by simp)
    intro y h
    cases h with
    | run a b => exact ((l m).1 a).app ((r m).1 b)
    | box a | supply _ a => exact (m.separate p a).elim
  | @pair Γ b r g x y _ _ _ ih _ =>
    apply agreesBase (by simp)
    intro z h
    generalize e : Plotkin.pair r g = t at h
    cases h with
    | pair a _ _ =>
      cases wkInj (T.ap.inj (T.ap.inj (T.lam.inj e)).1).2
      exact (ih m).1 a
    | _ => cases e
  | box _ ih =>
    apply agreesBase (by simp)
    intro y h
    cases h with
    | run a _ => cases a
    | box j => exact (ih m).1 j
  | supply _ p l r =>
    apply agreesBase (by simp)
    intro y h
    cases h with
    | run _ a => exact (m.symm.separate a p).elim
    | supply a b => exact ((l (m.under Iff.rfl)).1 a).abs.app ((r m).1 b)
  | fn _ ih =>
    apply agreesBase (by simp)
    intro y h
    cases h with | fn j => exact ((ih (m.under Iff.rfl)).1 j).abs
  | method _ ih =>
    apply agreesBase (by simp)
    intro y h
    cases h with
    | method j => exact etaCongr ((ih m).1 j)
    | take j | skip _ j => exact j.noSecond.elim
  | skip _ a _ ih =>
    apply agreesBase (by simp)
    intro y h
    cases h with
    | skip _ j => exact (ih m).1 j
    | method => exact a.noSecond.elim
  | take a ih =>
    apply agreesBase (by simp)
    intro y h
    cases h with
    | take j => exact (ih m).1 j
    | method => exact a.noSecond.elim

theorem Read.unique (a : Read Γ b k p x) (j : Read Γ b k p y) : x ≈β y :=
  (a.agrees (fun _ => Iff.rfl)).1 j

end FrontierResearch.Simple81
