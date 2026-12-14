import FrontierResearch.Hierarchy.PointPerpendicular
import FrontierResearch.Hierarchy.PointTerminalEta

/-! Collapse a family of erasure laws to a single template. The
patterns can have unrelated fillings away from the particular
position under test. Combine erasure with the final-slot theorem. -/
namespace FrontierResearch.Hierarchy.Erasure
open T Rows Trace Plotkin Layer
local infixl:72 " ⬝ " => T.ap

/-- First choose a syntax with the same beta-eta class and then
replace any marked parts. The two operations need not commute. -/
def InstanceOf (p t : T) := ∃ r, BetaEta.Eqv p r ∧ Fill 0 r t

structure Cover (d : Nat) (p : T) (l : List T) : Prop where
  scope : Scope d p
  fixed : ∀ t ∈ l, InstanceOf p t
  sees : ∀ i, i < d → ∃ t ∈ l, ∃ r, InstanceOf t r ∧ ExceptAt i 0 p r

def Erases (x p : T) := Within 0 (x ⬝ p)

variable {d n : Nat} {p q r s t u x : T} {l : List T}

theorem InstanceOf.erases (a : InstanceOf p t) (h : Erases x p) : Erases x t := by
  obtain ⟨r,g,f⟩ := a
  have e := (changeSyntax (BetaEta.Eqv.app (.refl x) g) 0).mp h
  have z := replace e (Patch.app (Patch.same x 0) f)
  exact (convWithin z _).mp e

theorem Cover.all (c : Cover d p l) (cx : Closed x) :
    (∀ t ∈ l, Erases x t) ↔ Erases x p := by
  refine ⟨fun h => ?_,fun e t a => (c.fixed t a).erases e⟩
  apply perpendicular (p:=x ⬝ p) (d:=d) (n:=0) ⟨bigger cx _,c.scope⟩
  intro i hi
  obtain ⟨t,g,r,k,f⟩ := c.sees i hi
  exact ⟨x ⬝ r,Patch.app (.same _ _) f,k.erases (h t g)⟩

def Local (n : Nat) (p t : T) := ∃ q, BetaEta.Eqv (over n p) q ∧ Fill n q t

theorem Local.erases (a : Local n p t) (cx : Closed x) (h : Erases x p) :
    Within n (x ⬝ t) := by
  obtain ⟨u,e,cu⟩ := h
  have z := e.map (over n) (fun j => j.rename _)
  rw [overClosed cu] at z
  change over n x ⬝ over n p ≈β u at z
  rw [overClosed cx] at z
  obtain ⟨q,g,f⟩ := a
  have w := (changeSyntax (BetaEta.Eqv.app (.refl x) g) n).mp ⟨_,z,bigger cu _⟩
  exact (convWithin (replace w (Patch.app (Patch.same x n) f)) n).mp w

/-- Two possible deletions of final padding blocks are harmless
when their marked versions are instances of the erased template
and their unmarked, padded versions agree. -/
theorem endpoints (h : Erases x p)
    (i : Local n p q) (j : Local n p r)
    (a : FinalSlot.Blocks n q s t) (b : FinalSlot.Blocks n r u t)
    (cx : Closed x) : x ⬝ s ≈β x ⬝ u := by
  obtain ⟨_,e,g⟩ := i.erases cx h
  obtain ⟨_,f,k⟩ := j.erases cx h
  have v := FinalSlot.Blocks.same (bigger cx n)
  exact (FinalSlot.contract (v.app a) e g).2.trans (FinalSlot.contract (v.app b) f k).2.symm

end FrontierResearch.Hierarchy.Erasure
