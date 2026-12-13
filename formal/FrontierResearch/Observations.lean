import FrontierResearch.Existence.Certificates
import FrontierResearch.Reuse.Controls
import FrontierResearch.Semidecision.Verify

/-! Reading guide. The first three statements use the raw D of the sheet.
In all four statements n+2 is the actual common arity. -/
namespace FrontierResearch.Observations
open T Rows Probe Diagram Existence Reuse Semi Information Diagonal

/-- One query per candidate is possible, but a fixed finite list for
existence fails even with a common left side and at most one class. -/
theorem finite (n : Nat) (c : Env) (ss : List T) :
    ∃ p q r, Domain (n+2) p ∧ Domain (n+2) q ∧ Domain (n+2) r ∧
      Single (n+2) p q ∧ ¬ HasSolution (n+2) p r ∧
      ∀ s ∈ ss, Enc (n+2) c p q s ↔ Enc (n+2) c p r s :=
  collision n (fun s t => ap (code (n+2) c (wrap (n+2) t)) s) ss

/-- Includes any deterministic strategy stopping on all reply functions. -/
theorem allReplies {n c} (hc : Markers (n+2) c)
    (answer : Reply → Prop) (stop : ∀ f, LocalAt answer f) :
    ¬ ∀ p q, Promise (n+2) p q →
      (answer (Enc (n+2) c p q) ↔ HasSolution (n+2) p q) := by
  intro h
  apply total n c answer stop
  intro p q d
  have e : Enc (n+2) c p q = oracle c p q :=
    funext fun s => propext (codes hc d.1.1.1 d.2.1.1.1 s)
  rw [← e]
  exact h p q d

/-- Exact reuse at one length implies exact reuse at every other
length above one, even with a different admissible marker list. -/
theorem allLengths {n k c d x} (hc : Markers (n+2) c) (hd : Markers (k+2) d)
    (hx : Closed x) : SameX (n+2) c x ↔ SameX (k+2) d x :=
  (Reuse.classification hc hx).2.trans (Reuse.classification hd hx).2.symm

/-- Both the whole-input and the body restriction, at the identity.
The input to the recognizer is the syntax of an η-free deed. -/
theorem identity {n c} (hc : Markers (n+2) c) (whole : Bool) :
    ¬ Recognizes CleanDeed (Enough (fragment whole (n+2)) (n+2) c ident) ∧
    ¬ Recognizes CleanDeed (fun s => ¬ Enough (fragment whole (n+2)) (n+2) c ident s) := by
  apply Semi.atI hc (fun _ h => h)
  · cases whole
    · exact fun _ h => h
    · exact fun _ h => CleanInput.body h
  · cases whole
    · exact fun _ h => h.body
    · exact fun _ h => h

end FrontierResearch.Observations
