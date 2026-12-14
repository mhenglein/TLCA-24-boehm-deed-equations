import FrontierResearch.Hierarchy.Joint
import FrontierResearch.Hierarchy.Primitive

/-! Uniform reduction from all primitive recursive matrices.
The output programs use only a fixed marker list and the given
representation of the matrix. They do not decide totality. -/
namespace FrontierResearch.Hierarchy
open T Candidate Probe Diagram Diagonal Information Program Semi

theorem fragmentBounds (w m) :
    (∀ p, CleanInput m p → fragment w m p) ∧ (∀ p, fragment w m p → Input m p) := by
  cases w
  · exact ⟨fun _ h => h.body,fun _ h => h.1⟩
  · exact ⟨fun _ h => h,fun _ h => h.1⟩

/-- One pair of syntax transformations for all instances of the matrix.
The probe is always a closed eta-free deed, including on negative inputs.
Both results use the same candidate. -/
theorem reduce {n c f} (hc : Markers (n+2) c) (p : Prim (f : Matrix)) :
    ∃ x s : Nat → T, Maps x ∧ Maps s ∧ ∀ e, Closed (x e) ∧ CleanDeed (s e) ∧
      (Point Closed (n+2) c (x e) ↔ Total f e) ∧
      (∀ w, Enough (fragment w (n+2)) (n+2) c (x e) (s e) ↔ Total f e) ∧
      (Enough (Input (n+2)) (n+2) c (x e) (s e) ↔ Total f e) := by
  obtain ⟨u,g,t⟩ := toTests p
  obtain ⟨v,h,l⟩ := joint hc
  refine ⟨fun e => state (u e) 0,fun e => v (u e),candidateMap.comp g,h.comp g,?_⟩
  intro e
  obtain ⟨a,b⟩ := l _ _ (t e)
  exact ⟨stateClosed (t e).closed _,a,pointIff hc (t e),
    fun w => b _ (fragmentBounds w _).1 (fragmentBounds w _).2,
    b _ (fun _ h => h.1) (fun _ h => h)⟩

/-- Two inhabited matrices, one accepting immediately and one never accepting. -/
theorem controls :
    Prim (fun _ : (Nat × Nat) × Nat => 0) ∧
    Prim (fun _ : (Nat × Nat) × Nat => 1) ∧
    (∀ e, Total (fun _ => 0) e) ∧ (∀ e, ¬ Total (fun _ => 1) e) := by
  refine ⟨.const _,.const _,fun _ _ => ⟨0,rfl⟩,?_⟩
  intro e h
  obtain ⟨_,j⟩ := h 0
  contradiction

/-- If the first failure is at j, j dummy arguments suffice to expose it. -/
theorem late (j : Nat) (u : Nat → Prop) (g : ∀ i, u i ↔ i < j) {z}
    (t : Tests z u) :
    ∃ r, Closed r ∧ Rows.Rigid r ∧ pad (state z 0) j ≈β reader r := by
  exact ⟨gate z j,gateClosed t.closed _,Rows.rigidApp (t.no _ (by rw [g];omega)) _,
    (before t j (fun i hi => (g i).mpr hi)).trans (unfoldState t.closed j)⟩

end FrontierResearch.Hierarchy
