import FrontierResearch.Hierarchy.PointBalance

/-! One λ-term for the equivalence closure of any two open streams. -/
namespace FrontierResearch.Hierarchy.Enumerable
open T Budget Trace Observe Plotkin
local infixl:72 " ⬝ " => T.ap

variable {l r : T} {test : T → Int}

theorem preserve (agree : ∀ i, test (sample l i) = test (sample r i))
    (stable : ∀ {u v}, u ≈β v → test u = test v)
    {x y} (e : H 0 l r x ≈β H 0 l r y) : test x = test y := by
  let P (u) := fun t => Mass l r test t u
  have complete (u) : Completes (P u) := by
    intro t v h k
    obtain ⟨w,g,_,j⟩ := h.finish agree stable (Budget.unrestricted k)
    exact ⟨w,g,j⟩
  have kept (u) : Kept (P u) := by
    intro t v h k
    obtain ⟨w,_,g,j⟩ := h.finish agree stable k
    exact (g rfl).symm ▸ j
  have init (t) : P (test t) (H 0 l r t) := by
    show Mass ..
    simpa only [H,Quotient.fee,Int.add_zero] using
      (Mass.f (i:=0) (x:=t) (test:=test) (Conv.refl l) (Conv.refl r)
        (Mass.g (i:=0) (.refl _) (.refl _)))
  obtain ⟨_,a,b⟩ := projectEqual (complete _) (complete _) (kept _) (kept _) (init x) (init y) e
  exact Mass.unique a b

theorem exactKernel (l r x y) :
    H 0 l r x ≈β H 0 l r y ↔ Quotient.Linked (sample l) (sample r) x y := by
  classical
  constructor
  · intro eq
    let test (z) : Int := if Quotient.Linked (sample l) (sample r) x z then 1 else 0
    have law {u v} (h : Quotient.Linked (sample l) (sample r) u v) : test u = test v := by
      have p : Quotient.Linked (sample l) (sample r) x u ↔
          Quotient.Linked (sample l) (sample r) x v :=
        ⟨fun j => j.trans h, fun j => j.trans h.symm⟩
      simp only [test,p]
    have h := preserve (test:=test) (fun i => law (.edge i)) (fun e => law (.beta e)) eq
    apply Classical.byContradiction
    intro bad
    simp [test,Quotient.Linked.beta (a:=sample l) (b:=sample r) (Conv.refl x),bad] at h
  · intro h
    induction h with
    | beta e => exact (((Conv.refl _).app e).app (.refl _)).app (.refl _)
    | edge i => exact identify ..
    | symm _ k => exact k.symm
    | trans _ _ k m => exact k.trans m

def merge := wrap 3 (H 0 (v 2) (v 1) (v 0))

theorem mergeClosed : Closed merge := by
  have t := Commands.substituted (n:=3) (σ:=fun i => if i < 3 then v i else ident)
    (by intro i; split; exact ‹_›; exact bigger (p:=ident) (Nat.zero_lt_succ _) _)
    (H 0 (v 2) (v 1) (v 0))
  rw [subH] at t
  exact t

theorem run (l r x) : merge ⬝ l ⬝ r ⬝ x ≈β H 0 l r x := by
  have e := full 3 (H 0 (v 2) (v 1) (v 0)) (push x (push r (one l)))
  rw [subH] at e
  exact e

theorem streamQuotient (l r x y) :
    merge ⬝ l ⬝ r ⬝ x ≈β merge ⬝ l ⬝ r ⬝ y ↔ Quotient.Linked (sample l) (sample r) x y := by
  rw [changeSides (run ..) (run ..),exactKernel]

end FrontierResearch.Hierarchy.Enumerable
