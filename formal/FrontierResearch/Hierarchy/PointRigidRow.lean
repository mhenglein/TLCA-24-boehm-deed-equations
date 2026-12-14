import FrontierResearch.Hierarchy.PointCoverRow

/-! One exact retaining deed at every rigid candidate. Any two
distinct indecomposable tags include a good choice. -/
namespace FrontierResearch.Hierarchy.Stock
open T Rows Permanent Candidate
local infixl:72 " ⬝ " => T.ap

def ExactAt (n : Nat) (c : Env) (x a : T) :=
  ∀ z, Reads (n+1) c z (Permanent.slot n x a) →
    ∀ p q, Input (n+1) p → Input (n+1) q → (Answer n x p q ↔ Bit c z p q)

variable {n : Nat} {a x p : T} {c : Env}

theorem rowFits (cx : Closed x) (r : Rigid x) (ta : Atom a) (n) :
    Fits (Eq x) a 0 (n+1) (Permanent.slot n x a) (fun i => observed n x (v i)) := by
  intro i hi
  by_cases h : i < n
  · have z : ∀ t, x = t → Closed t := by rintro _ rfl; exact cx
    obtain ⟨_,v⟩ := regular (n:=0) z ta.closed ((selectors n).nf i h)
    rw [slotTail h]
    simp only [observed,sub,tail h,fan]
    exact ⟨⟨_,.app ta.rigid (.token _) v⟩,rigidApp ta.rigid _⟩
  · have : i = n := by omega
    subst i
    rw [slotFirst cx]
    simp only [observed,sub,first cx,fixed cx]
    exact ⟨⟨_,.base rfl⟩,r⟩

theorem twoReadings (cx : Closed x) (r : Rigid x) (ta : Atom a)
    (j : Input (n+1) p) : Matches (Eq x) a 0 (sub (Permanent.slot n x a) p) (observed n x p) := by
  have z : ∀ t, x = t → Closed t := by rintro _ rfl; exact cx
  have k := (cover z ta.closed (rowFits cx r ta n) j.1 j.2.2).1
  unfold observed at *
  simp only [subSub,sub] at k ⊢
  exact k

theorem exactAt (hc : Markers (n+1) c) (cx : Closed x) (r : Rigid x)
    (ta : Atom a) (s : Safe (Eq x) a) : ExactAt n c x a := by
  intro z h p q f g
  refine ⟨sound hc f g h,fun e => ?_⟩
  obtain ⟨_,b⟩ := twoReadings cx r ta f
  obtain ⟨_,d⟩ := twoReadings cx r ta g
  rw [Bit,← Diagram.codes hc f g,encoded f g h] at e
  exact Probe.originalRow.mpr (fanReflect (bounded cx f) (bounded cx g) (b.reflect d ta s e))

theorem alternatives (hc : Markers (n+1) c) (cx : Closed x) (r : Rigid x)
    {b} (ta : Atom a) (tb : Atom b) (ne : ¬ a ≈β b) :
    ExactAt n c x a ∨ ExactAt n c x b :=
  (either x ta tb ne).imp (exactAt hc cx r ta) (exactAt hc cx r tb)

theorem allButOne (hc : Markers (n+1) c) (cx : Closed x) (r : Rigid x) :
    ∃ j, ∀ i, j ≠ i → ExactAt n c x (stone i) := by
  obtain ⟨j,h⟩ := atMostOne x
  exact ⟨j,fun i ne => exactAt hc cx r (stoneAtom i) (h i ne)⟩

theorem single (hc : Markers (n+1) c) (cx : Closed x) (r : Rigid x) :
    ∃ z, Witness n c x z ∧
      ∀ p q, Input (n+1) p → Input (n+1) q → (Answer n x p q ↔ Bit c z p q) := by
  obtain ⟨j,h⟩ := allButOne hc cx r
  obtain ⟨z,g,k⟩ := witness hc cx (stoneAtom (j+1)).closed
  exact ⟨z,g,h _ (Nat.ne_of_lt (Nat.lt_succ_self j)) _ k⟩

end FrontierResearch.Hierarchy.Stock
