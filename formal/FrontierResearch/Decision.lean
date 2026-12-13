import FrontierResearch.Partition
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

theorem constraints (p q u w) :
    Constraints p q u w (close (graph p q u w) (root p) (root q)) :=
  ⟨close_consistent _ _ _,close_eq _ _ _,fun _ hs h => close_forced hs h⟩

/-- True iff the first equation implies the second on all closed probes,
under the syntactic hypotheses of includes_iff. -/
def includes (p q u w : T) : Bool :=
  let colour := close (graph p q u w) (root p) (root q)
  decide (colour (root u) = colour (root w))

def equivalent (p q u w : T) := includes p q u w && includes u w p q

theorem includes_iff {m c p q u w} (hc : Markers m c)
    (a : CleanBody m p) (b : CleanBody m q) (f : CleanBody m u) (g : CleanBody m w) :
    includes p q u w = true ↔ EncodedInclusion c p q u w := by
  unfold includes
  exact decide_eq_true_iff.trans (criterion hc a b f g (constraints ..))

theorem equivalent_iff {m c p q u w} (hc : Markers m c)
    (a : CleanBody m p) (b : CleanBody m q) (f : CleanBody m u) (g : CleanBody m w) :
    equivalent p q u w = true ↔
      ∀ s, Closed s → (Solves (normalized c p) (normalized c q) s ↔
        Solves (normalized c u) (normalized c w) s) := by
  rw [equivalent,Bool.and_eq_true,includes_iff hc a b f g,includes_iff hc f g a b]
  exact ⟨fun h s hs => ⟨h.1 s hs,h.2 s hs⟩,
    fun h => ⟨fun s hs => (h s hs).mp,fun s hs => (h s hs).mpr⟩⟩

/-- The positive answer also entails inclusion of the original solution sets. -/
theorem transfer {n p q u w}
    (a : CleanBody (n+1) p) (b : CleanBody (n+1) q)
    (f : CleanBody (n+1) u) (g : CleanBody (n+1) w)
    (h : includes p q u w = true) (x : T) :
    Solves (wrap (n+1) p) (wrap (n+1) q) x →
      Solves (wrap (n+1) u) (wrap (n+1) w) x :=
  bodyInclusion (selectors _) a b f g ((includes_iff (selectors _) a b f g).mp h) x

namespace Tests
local infixl:72 " ⬝ " => T.ap

/-- The reverse implication fails at a = J, b = I (see Diagram.strict). -/
theorem strictPair :
    let p := v 0 ⬝ v 1
    let q := v 0 ⬝ ident
    includes p q (p ⬝ ident) (q ⬝ ident) = true ∧
    includes (p ⬝ ident) (q ⬝ ident) p q = false ∧
    equivalent p q q p = true := by decide

/-- A head referring to an outer label can survive within a template:
its first argument contains a local. The merge has to pass under a lambda. -/
def localCall (i : Nat) := v 0 ⬝ lam (v (i+1) ⬝ (v 0 ⬝ v 0))

theorem underLambda :
    CleanBody 2 (localCall 0) ∧ CleanBody 2 (localCall 1) ∧
    includes (v 0) (v 1) (localCall 0) (localCall 1) = true ∧
    includes (v 0) (v 0) (localCall 0) (localCall 1) = false := by
  refine ⟨by simp [CleanBody,Input,Neutral,Head,localCall],
    by simp [CleanBody,Input,Neutral,Head,localCall],?_⟩
  decide

/-- The inner call ignores the binder and is lowered before it is recorded. -/
def independent (i : Nat) := v 0 ⬝ lam (v 0 ⬝ (v (i+1) ⬝ ident))

theorem lowered :
    CleanBody 2 (independent 0) ∧ CleanBody 2 (independent 1) ∧
    includes (v 0) (v 1) (independent 0) (independent 1) = true ∧
    equivalent (v 0) (v 1) (independent 0) (independent 1) = false := by
  refine ⟨by simp [CleanBody,Input,Neutral,Head,independent,ident],
    by simp [CleanBody,Input,Neutral,Head,independent,ident],?_⟩
  decide

end Tests


end FrontierResearch.Graph
