import FrontierResearch.Simple81.Bodies
import FrontierResearch.Reading

/-! Issue 84, C200. No two four-site expansions can hide a change at
the same closed candidate. No Simple hypothesis is needed. -/
namespace FrontierResearch.Simple81
open T Rows Information

def originalBit (n i j k l : Nat) (x : T) :=
  Solves (wrap (n+2) (side n false i j)) (wrap (n+2) (side n true k l)) x

def encodedBit (n : Nat) (c : Env) (i j k l : Nat) (s : T) :=
  Enc (n+2) c (side n false i j) (side n true k l) s

/-- One η-free deed for the raw code, chosen before the four depths.
The candidate ranges over all closed terms, including divergent ones. -/
theorem oneDeed {n c x} (hc : Markers (n+2) c) (hx : Closed x) :
    ∃ s, CleanDeed s ∧ ∀ i j k l,
      encodedBit n c i j k l s ↔ originalBit n i j k l x := by
  let a : Candidate.Assignment (n+2) := ⟨readings n x,fun i _ => closedReadings hx n i⟩
  obtain ⟨s,cs,f⟩ := Reading.realize hc a
  exact ⟨s,cs,fun i j k l => (f _ _ (input ..) (input ..)).trans (rowIff hx ..)⟩

/-- Even one-way inclusion on normalized codes transfers within this family. -/
theorem transfer {n c i j k l i' j' k' l'} (hc : Markers (n+2) c)
    (inc : EncodedInclusion c (side n false i j) (side n true k l)
      (side n false i' j') (side n true k' l')) {x} (hx : Closed x) :
    originalBit n i j k l x → originalBit n i' j' k' l' x := by
  have e := (relation hc (input ..) (input ..) (input ..) (input ..)).mp inc
  exact fun h => (rowIff hx ..).mp
    (e _ (fun i _ => closedReadings hx n i) ((rowIff hx ..).mpr h))

/-- Equality on all closed probes cannot change the answer at the
same X, in particular for the reference 0001 and all 81 vectors. -/
theorem sameCandidate {n c i j k l i' j' k' l'} (hc : Markers (n+2) c)
    (same : ∀ s, Closed s → (encodedBit n c i j k l s ↔ encodedBit n c i' j' k' l' s))
    {x} (hx : Closed x) : originalBit n i j k l x ↔ originalBit n i' j' k' l' x := by
  obtain ⟨s,cs,h⟩ := oneDeed hc hx
  exact (h ..).symm.trans ((same s cs.1.1).trans (h ..))

/-- Both bits occur at the reference. In fact one constant candidate
always solves every member, while Ω always fails the swap law. -/
theorem controls (n i j k l) :
    (Closed (wrap 3 ident) ∧ originalBit n i j k l (wrap 3 ident)) ∧
    (Closed loop ∧ ¬originalBit n i j k l loop) := by
  have a : Closed (wrap 3 ident) := by simp [Closed,ident]
  have b : Closed loop := by simp [Closed,loop,delta]
  refine ⟨⟨a,(original a ..).mpr ?_⟩,b,fun h => ?_⟩
  · have f (x y z) : ap (ap (ap (wrap 3 ident) x) y) z ≈β ident :=
      full 3 ident (push z (push y (one x)))
    exact ⟨(f ..).trans (f ..).symm,(f ..).trans (f ..).symm⟩
  · have j := ((original b ..).mp h).2
    have e := (cancel (rigidApp (rigidApp rigidLoop (v 2)) (v 0))
                     (rigidApp (rigidApp rigidLoop (v 1)) (v 0)) j).2
    cases uniqueNF (p:=v 1) (q:=v 2) trivial trivial e

end FrontierResearch.Simple81
