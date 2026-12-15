import FrontierResearch.Simple81.Boundary

/-! A rigid last reading which can generate extra data on its left
spine. The first reading can therefore align two adjacent histories. -/
namespace FrontierResearch.Simple81.Tape
open T Rows Trace Plotkin
local infixl:72 " ⬝ " => T.ap

def fork (x : T) := x ⬝ x ⬝ eta x ⬝ eta x
def d := lam (fork (v 0 ⬝ v 0))
def root := d ⬝ d
def edge := eta root

theorem normal : Normal d := by
  simp [d,fork,eta,wk,ren,Head]

theorem shut : Closed root := by
  simp [Closed,root,d,fork,eta,wk,ren]

theorem closedEdge : Closed edge := by
  rw [edge,eta,wk,fixedRen shut]
  exact ⟨bigger shut 1,Nat.zero_lt_succ _⟩

theorem unfoldRoot : root ≈β root ⬝ root ⬝ edge ⬝ edge := by
  apply Conv.trans (beta ..)
  simp only [fork,subEta,sub,one]
  exact .refl _

inductive Spine : T → Prop
  | base : Spine root
  | more {x : T} (t) : Spine x → Spine (x ⬝ t)

theorem Spine.head {x} (h : Spine x) : Head x := by
  cases h <;> intro p e <;> cases e

theorem Spine.step {x y} (h : Spine x) (e : Par x y) : Spine y := by
  induction h generalizing y with
  | base =>
    cases e with
    | app l r =>
      rw [still normal l,still normal r]
      exact .base
    | beta l r =>
      rw [still normal r,still (show Normal (fork (v 0 ⬝ v 0)) from normal) l]
      simp only [fork,subEta,sub,one]
      exact .more _ (.more _ (.more _ .base))
  | more _ h ih =>
    cases e with
    | app l _ => exact .more _ (ih l)
    | beta => exact (h.head _ rfl).elim

theorem rigid : Rigid root := by
  have keep {x y n} (k : Run n x y) (h : Spine x) : Spine y := by
    induction k with
    | nil => exact h
    | step e _ ih => exact ih (h.step e)
  rintro p ⟨_,_,_,a,b⟩
  obtain ⟨_,rfl,_⟩ := peelLam b
  exact (keep a .base).head _ rfl

def direct (i) := expand i root

theorem closedDirect (i) : Closed (direct i) :=
  Shift.shutOfFixed (by intro s; rw [direct,subExpand,fixed shut])

theorem applied {i} (h : i ≤ 1) (t) : direct i ⬝ t ≈β root ⬝ t := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact .refl _
  · exact etaCall ..

theorem directIff {i k} (hi : i ≤ 1) (hk : k ≤ 1) :
    direct i ≈β direct k ↔ i = k := by
  constructor
  · intro e
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · rfl
    · exact (rigid _ e).elim
    · exact (rigid _ e.symm).elim
    · rfl
  · rintro rfl; exact .refl _

end FrontierResearch.Simple81.Tape
