import FrontierResearch.Certificate.Identify

namespace FrontierResearch.Negative
open T Diagram Trace Probe Existence Information

/-- The residual on the right cannot contain the fresh last variable. -/
theorem impossible (n p) : ¬ HasSolution (n+2) (v 0) (wk p) := by
  rintro ⟨x,_,e⟩
  have q : v 0 ≈β wk (sub (row n x) p) := by
    have j := originalRow.mp e
    change v 0 ≈β sub (ext (row n x)) (wk p) at j
    rw [throughWk] at j
    exact j
  have all (t) : t ≈β sub (row n x) p := by
    have z := q.inst (one t)
    rw [dropWk] at z
    exact z
  exact absurd (uniqueNF (p:=ident) (q:=konst) trivial trivial
      ((all _).trans (all _).symm)) (by simp [ident,konst])

/-- The comparison is against all pairs, not just pairs of this shape.
At arity two, p is any clean neutral template in the first variable. -/
theorem sharp {n c p} (hc : Markers (n+2) c) (hp : CleanBody (n+1) p) :
    Domain (n+2) (v 0) (wk p) ∧ ¬ HasSolution (n+2) (v 0) (wk p) ∧
    (∃ s t, CleanDeed s ∧ CleanDeed t ∧ Forces (n+2) c (v 0) (wk p) [s,t]) ∧
    ∀ ss, Forces (n+2) c (v 0) (wk p) ss → 2 ≤ ss.length := by
  have d := (admissible hp).1
  have no := impossible n p
  refine ⟨d,no,?_,fun _ => lower d no⟩
  obtain ⟨s,t,e,f,h⟩ := isolate hc hp
  refine ⟨s,t,e,f,?_⟩
  intro u w g j
  rcases (h _ _ g).mp j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Iff.rfl
  · exact iff_of_false no (by rintro ⟨x,hx,k⟩; exact no ⟨x,hx,Conv.symm k⟩)

theorem projections {c} (hc : Markers 2 c) :
    (∃ s t, CleanDeed s ∧ CleanDeed t ∧ Forces 2 c (v 0) (v 1) [s,t]) ∧
    ∀ ss, Forces 2 c (v 0) (v 1) ss → 2 ≤ ss.length :=
  (sharp (n:=0) hc (root 0).body).2.2

theorem nontrivial {c} (hc : Markers 2 c) :
    ∃ s t, CleanDeed s ∧ CleanDeed t ∧
      Forces 2 c (v 0) (ap (v 1) (ap (v 1) (v 1))) [s,t] :=
  (sharp (n:=0) (p:=ap (v 0) (ap (v 0) (v 0))) hc
    (by simp [CleanBody,Input,Neutral,Head])).2.2.1

end FrontierResearch.Negative
