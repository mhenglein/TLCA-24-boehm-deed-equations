import FrontierResearch.Hierarchy.PointRotor
import FrontierResearch.Simple81.Answer

/-! A protected iteration. Unlike Rotation.roll, an update does not
emit a tag. Two different finite numbers of steps are allowed. -/
namespace FrontierResearch.Simple81.Orbit
open T Budget Hierarchy.Rotation
local infixl:72 " ⬝ " => T.ap

def stepBody := wrap 3 (v 0 ⬝ Hierarchy.Rotation.call (v 3) (v 2) (v 2 ⬝ v 1))
def seek (f x) := Hierarchy.Rotation.call (gate stepBody) f x

theorem subSeek (σ f x) : sub σ (seek f x) = seek (sub σ f) (sub σ x) := by
  simp only [seek,Hierarchy.Rotation.call,sub,fixed (gateData _).1]
  rfl

theorem congr {f g x y} (a : f ≈β g) (b : x ≈β y) : seek f x ≈β seek g y :=
  (((Conv.refl _).app a).app b).app (.refl _)

theorem releaseStep (f x) :
    Path 0 (result stepBody ⬝ f ⬝ x ⬝ ident) (seek f (f ⬝ x)) := by
  have h := deliver 2 (Hierarchy.Rotation.call (v 3) (v 2) (v 2 ⬝ v 1))
    (fun _ => gate stepBody) (push ident (push x (one f)))
  exact joinFree h (Budget.identity _)

theorem advance (f x) : seek f x ≈β seek f (f ⬝ x) :=
  ((((release stepBody).app _).app _).app _).conv.trans (releaseStep ..).conv

inductive Seen (f x : T) : T → Prop
  | atTime {g y} (i : Nat) : f ≈β g → iter f x i ≈β y → Seen f x (seek g y)

variable {f x y t u : T}

theorem Seen.finish {w} (a : Seen f x t) (s : Step w t u) :
    ∃ v, Path 0 u v ∧ (w = false → u = v) ∧ Seen f x v := by
  cases a with
  | atTime i h k =>
    cases s with
    | app j m =>
      rw [still (p:=ident) trivial m.par]
      cases j with
      | app j b =>
        cases j with
        | app j a =>
          have c := h.trans a.par.conv
          have d := k.trans b.par.conv
          rcases opened j with rfl|⟨rfl,path⟩
          · exact ⟨_,.nil,fun _ => rfl,.atTime i c d⟩
          · exact ⟨_,joinFree (((path.app _).app _).app _) (releaseStep ..),
              by simp,.atTime (i+1) c (c.app d)⟩

theorem complete (f x) : Completes (Seen f x) := by
  intro t u a j
  obtain ⟨_,k,_,e⟩ := a.finish (Budget.unrestricted j)
  exact ⟨_,k,e⟩

theorem kept (f x) : Kept (Seen f x) := by
  intro t u a j
  obtain ⟨_,_,k,e⟩ := a.finish j
  exact (k rfl).symm ▸ e

theorem startSeen (f x) : Seen f x (seek f x) := .atTime 0 (.refl _) (.refl _)

theorem move (f x i) : seek f x ≈β seek f (iter f x i) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact ih.trans (advance ..)

/-- A single template for all finite orbit shifts, even on open data. -/
theorem kernel (f x y) :
    seek f x ≈β seek f y ↔ ∃ i j, iter f x i ≈β iter f y j := by
  constructor
  · intro e
    obtain ⟨_,l,r⟩ := projectEqual (complete f x) (complete f y)
      (kept f x) (kept f y)
      (startSeen ..) (startSeen ..) e
    cases l with
    | atTime i _ a =>
      cases r with
      | atTime j _ b => exact ⟨i,j,a.trans b.symm⟩
  · rintro ⟨i,j,e⟩
    exact (move ..).trans ((congr (.refl _) e).trans (move ..).symm)

end FrontierResearch.Simple81.Orbit
