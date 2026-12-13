import FrontierResearch.Decoder

/-!
Cross-arity readout for the canonical marker prefix.  The two inputs may have
different known prefix lengths, but the same marker environment is used on
both sides.  This file deliberately records the information that the closed
encoded solution set determines.  It does not silently turn equality of
closed saturated instances into equality of open residual terms.
-/
namespace FrontierResearch.Arities
open T Observe
local infixl:72 " ⬝ " => T.ap

/-- The encoded equation when the left and right prefix lengths may differ. -/
def CrossEnc (m n : Nat) (c : Env) (p q s : T) : Prop :=
  Solves (code m c (wrap m p)) (code n c (wrap n q)) s

/-- A common readout environment works for both prefix lengths. -/
theorem crossEncoded {m n : Nat} {c : Env} {p q s : T} {a : Env}
    (hp : Input m p) (hq : Input n q)
    (h : ∀ i, i < max m n → s ⬝ c i ≈β a i) :
    CrossEnc m n c p q s ↔ sub a p ≈β sub a q := by
  unfold CrossEnc Solves
  apply changeSides
  · exact readBody hp.1 (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)))
  · exact readBody hq.1 (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))

/-- Every finite closed tuple is read by one closed probe. -/
theorem closedTupleProbe {m n : Nat} {c : Env} {p q : T} {a : Env}
    (hp : Input m p) (hq : Input n q)
    (hc : Markers (max m n) c)
    (ha : ∀ i, i < max m n → Closed (a i)) :
    ∃ s, Closed s ∧ Reads (max m n) c s a ∧
      (CrossEnc m n c p q s ↔ sub a p ≈β sub a q) := by
  obtain ⟨d,hd,rd⟩ := Observe.decoder hc
  let s := via d (table (max m n) a)
  have ts : Scope 0 (table (max m n) a) := by
    apply tableScope
    intro i hi
    exact ha i hi
  have hs : Closed s := viaScope hd ts
  have rs : Reads (max m n) c s a := viaReads rd a
  refine ⟨s,hs,rs,crossEncoded hp hq (fun i hi => rs i hi)⟩

/-- Equality of all closed encoded answers determines the fully saturated
closed relation, even when the two known prefix lengths differ. -/
theorem solutionSetDeterminesSaturated {m n : Nat} {c : Env} {p q u w : T}
    (hp : Input m p) (hq : Input n q)
    (hu : Input m u) (hw : Input n w)
    (hc : Markers (max m n) c)
    (same : ∀ s, Closed s →
      (CrossEnc m n c p q s ↔ CrossEnc m n c u w s)) :
    ∀ a, (∀ i, i < max m n → Closed (a i)) →
      (sub a p ≈β sub a q ↔ sub a u ≈β sub a w) := by
  intro a ha
  obtain ⟨s,hs,rs,l⟩ := closedTupleProbe hp hq hc ha
  have r := crossEncoded hu hw (fun i hi => rs i hi)
  exact l.symm.trans ((same s hs).trans r)

end FrontierResearch.Arities
