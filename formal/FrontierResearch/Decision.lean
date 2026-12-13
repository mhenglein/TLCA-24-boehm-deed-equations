import FrontierResearch.CompileGraph
import FrontierResearch.Realize
import FrontierResearch.Relation
import FrontierResearch.Finite

/-! Containment of two closed deed relations is decidable from the four
clean bodies. The checker does not evaluate a probe or a beta equality. -/
namespace FrontierResearch.Graph
open T Diagram

def Constraints (p q u w : T) (c : Nat → Nat) :=
  Consistent (graph p q u w) c ∧ c (root p) = c (root q) ∧
    ∀ s, Holds (graph p q u w) s → s (root p) ≈β s (root q) → Respects c s

theorem normalClean {m p} (h : CleanBody m p) : Normal p ∧ EtaFree p :=
  ⟨h.1.2.2,h.2⟩

/-- Necessity of every forced merge holds even for open substitutions. -/
theorem sound {m p q u w c} (a : CleanBody m p) (b : CleanBody m q)
    (f : CleanBody m u) (g : CleanBody m w) (h : Constraints p q u w c)
    (z : c (root u) = c (root w)) (s : Env) (eq : sub s p ≈β sub s q) :
    sub s u ≈β sub s w := by
  have lit := (graphGood (normalClean a) (normalClean b) (normalClean f) (normalClean g)).2.inst s
  have same : sub s (originalTerm (root p)) ≈β sub s (originalTerm (root q)) := by
    rw [rootOriginal a.1.2 a.2,rootOriginal b.1.2 b.2]
    exact eq
  have yes := h.2.2 _ lit same _ _ z
  simpa only [rootOriginal f.1.2 f.2,rootOriginal g.1.2 g.2] using yes

/-- If the outputs remain apart, realize the table on closed states.
It suffices to cover the four roots and the labels of the m parameters. -/
theorem complete {m p q u w c} (a : CleanBody m p) (b : CleanBody m q)
    (f : CleanBody m u) (g : CleanBody m w) (h : Constraints p q u w c)
    (incl : TupleInclusion m p q u w) : c (root u) = c (root w) := by
  let l := root p + root q + root u + root w + 3*m + 1
  have ok := (graphGood (normalClean a) (normalClean b) (normalClean f) (normalClean g)).1
  obtain ⟨s,run,cl,beta⟩ := model ok h.1 l
  obtain ⟨x,y⟩ := splitHolds run
  have cs : ∀ i, i < m → Closed (inputs s i) := by
    intro i hi
    exact cl (number (v i)) (by simp only [number,l]; omega)
  have first := (beta (root p) (root q) (by unfold l; omega)
    (by unfold l; omega)).mpr h.2.1
  have cond := (changeSides (rootReplay a.1.2 a.2 (splitHolds x).1)
    (rootReplay b.1.2 b.2 (splitHolds x).2)).mpr first
  have out := (changeSides (rootReplay f.1.2 f.2 (splitHolds y).1)
    (rootReplay g.1.2 g.2 (splitHolds y).2)).mp (incl _ cs cond)
  exact (beta _ _ (by unfold l; omega) (by unfold l; omega)).mp out

theorem criterion {m c p q u w r} (hc : Markers m c) (a : CleanBody m p)
    (b : CleanBody m q) (f : CleanBody m u) (g : CleanBody m w)
    (h : Constraints p q u w r) :
    r (root u) = r (root w) ↔ EncodedInclusion c p q u w := by
  rw [relation hc a.1 b.1 f.1 g.1]
  exact ⟨fun z s _ => sound a b f g h z s,complete a b f g h⟩

end FrontierResearch.Graph
