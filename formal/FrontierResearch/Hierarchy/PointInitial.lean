import FrontierResearch.Hierarchy.PointLaw

/-! A single term realizes exactly the normal consequences common
to all closed abstraction-valued solutions of these finite laws.
It has an exact deed which also retains its first reading. -/
namespace FrontierResearch.Hierarchy.OpenLaw
open T Candidate Rows Plotkin
local infixl:72 " ⬝ " => T.ap

variable {o z : Op} {l : Edges} {n : Nat} {p q : T} {m : Env}

def itself (o : Op) : Model where
  op := o
  x := reader o
  closed := shut o
  abstracted := etaLam _
  reflects _ _ h :=
    (unfoldReader ..).trans (((Conv.refl (tag 1)).app h).trans (unfoldReader ..).symm)

theorem taggedAt (o n p) :
    sub (labels 2) (sub (row n (reader o)) p) = sub (atRow o n).val p := subSub ..

theorem exactAt (g : Typed o) (hm : Markers (n+1) m) :
    ∃ s, Information.CleanDeed s ∧ s ⬝ m n ≈β reader o ∧
      Quotient.IdenticalBit (n+1) m (reader o) s := by
  obtain ⟨s,cs,v,h,f⟩ := deed (c:=itself o) hm (g _)
  refine ⟨s,cs,v,fun p q a b => ⟨fun e => ?_,f p q a b⟩⟩
  apply (Diagram.codes hm a b _).mp
  apply (encoded a b h).mpr
  have t := (Probe.originalRow.mp e).inst (labels 2)
  rwa [taggedAt,taggedAt] at t

theorem solution (g : Typed o) (hm : Markers (n+1) m) :
    Point Closed (n+1) m (reader o) := by
  obtain ⟨s,cs,_,h⟩ := exactAt g hm
  intro p q u w a b d e same
  exact (h p q a b).trans ((same s cs.1.1).trans (h u w d e).symm)

/-- Quantification over all closed abstraction-valued solutions
can be replaced by one concrete β-conversion. -/
theorem common (g : Typed z) (f : Types l) (pr : Projects z l)
    (a : Scope (n+1) p) (b : Normal p) (h : Scope (n+1) q) (j : Normal q) :
    sub (row n (reader (payload z l))) p ≈β sub (row n (reader (payload z l))) q ↔
    ∀ x, Ground.Lambda x → Laws x l → sub (row n x) p ≈β sub (row n x) q := by
  constructor
  · intro yes x cx s
    let c := system cx pr s
    have atTags := yes.inst (labels 2)
    rw [taggedAt,taggedAt] at atTags
    exact normalReflection (c:=c) (typedPayload g f _) a b h j atTags
  · intro all
    exact all _ ⟨shut _,etaLam _⟩ (preserves pr)

theorem commonFields (l : Tests) (a : Input (n+1) p) (b : Input (n+1) q) :
    Solves (wrap (n+1) p) (wrap (n+1) q) (reader (payload pull (edges l))) ↔
    ∀ x, Ground.Lambda x → Laws x (edges l) → Solves (wrap (n+1) p) (wrap (n+1) q) x := by
  simp only [Probe.originalRow]
  exact common typedPull (shared l).2 (shared l).1 a.1 a.2.2 b.1 b.2.2

end FrontierResearch.Hierarchy.OpenLaw
