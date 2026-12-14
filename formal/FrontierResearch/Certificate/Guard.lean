import FrontierResearch.Rows

/-! The only source of the free head is the marked application.
The mark is a beta class, so independent reductions of its copies are safe. -/
namespace FrontierResearch.Period
open T Rows
local infixl:72 " ⬝ " => T.ap

inductive Guard (t : T) : Nat → T → Prop where
  | var {i d} : i ≠ d → Guard t d (v i)
  | mark {a d} : a ≈β t → Guard t d (v d ⬝ a)
  | app : Guard t d f → Guard t d a → Guard t d (f ⬝ a)
  | abs {p} : Guard t (d+1) p → Guard t d (lam p)

theorem Guard.rename {t d p e} (a : Closed t) (h : Guard t d p)
    {r : Nat → Nat} (hr : ∀ i, r i = e ↔ i = d) : Guard t e (ren r p) := by
  induction h generalizing e r with
  | var j => exact .var (fun x => j ((hr _).mp x))
  | @mark x d j =>
    simp only [ren,(hr d).mpr rfl]
    have z := j.map (ren r) (fun u => u.rename r)
    rw [fixedRen a] at z
    exact .mark z
  | app _ _ f x => exact .app (f hr) (x hr)
  | abs _ f =>
    apply Guard.abs
    apply f
    intro i
    cases i <;> simp [up,hr]

theorem Guard.inst {t d p e} (a : Closed t) (h : Guard t d p)
    {s : Env} (m : s d = v e) (ok : ∀ i, i ≠ d → Guard t e (s i)) :
    Guard t e (sub s p) := by
  induction h generalizing e s with
  | var j => exact ok _ j
  | mark j =>
    simp only [sub,m]
    have z := j.inst s
    rw [fixed a] at z
    exact .mark z
  | app _ _ f x => exact .app (f m ok) (x m ok)
  | abs _ f =>
    apply Guard.abs
    refine f (by simp [ext,m]) ?_
    intro i hi
    cases i with
    | zero => exact .var (by omega)
    | succ i => exact (ok i (by omega)).rename a (by simp)

theorem Guard.step {t d p q} (a : Closed t) (h : Guard t d p)
    (e : Par p q) : Guard t d q := by
  induction e generalizing d with
  | var => exact h
  | app f x hf hx =>
    cases h with
    | mark j => cases f; exact .mark (x.conv.symm.trans j)
    | app u w => exact .app (hf u) (hx w)
  | abs _ ih => cases h with | abs g => exact .abs (ih g)
  | beta _ _ f x =>
    cases h with
    | app u w =>
      cases u with
      | abs g =>
        apply (f g).inst a (s:=one _) rfl
        intro i hi
        cases i with
        | zero => exact x w
        | succ => exact .var (by omega)

theorem Guard.path {n t d p q} (a : Closed t) (h : Guard t d p)
    (e : Run n p q) : Guard t d q := by
  induction e with
  | nil => exact h
  | step j _ ih => exact ih (h.step a j)

theorem Guard.safe {t d p} (j : Scope d p) : Guard t d p := by
  induction p generalizing d with
  | v i => exact .var (Nat.ne_of_lt j)
  | ap _ _ f x => exact .app (f j.1) (x j.2)
  | lam _ f => exact .abs (f j)

theorem tagForced {w t u y} (cw : Closed w) (ct : Closed t)
    (h : w ⬝ (v 0 ⬝ t) ≈β v 0 ⬝ u ⬝ y) : t ≈β u := by
  obtain ⟨_,_,_,l,r⟩ := h
  have g := (Guard.app (Guard.safe cw) (Guard.mark (Conv.refl t))).path ct l
  have decomp {n z} (e : Run n (v 0 ⬝ u ⬝ y) z) :
      ∃ u' y', z = v 0 ⬝ u' ⬝ y' ∧ u ≈β u' := by
    clear r
    induction n generalizing u y with
    | zero => cases e; exact ⟨_,_,rfl,.refl _⟩
    | succ _ ih =>
      cases e with
      | step j b =>
        cases j with
        | app f _ =>
          cases f with
          | app v0 k =>
            cases v0
            obtain ⟨_,_,e',a⟩ := ih b
            exact ⟨_,_,e',k.conv.trans a⟩
  obtain ⟨_,_,rfl,e⟩ := decomp r
  cases g with
  | app f _ =>
    cases f with
    | mark j => exact j.symm.trans e.symm
    | app v0 _ => cases v0 with | var j => exact (j rfl).elim

end FrontierResearch.Period
