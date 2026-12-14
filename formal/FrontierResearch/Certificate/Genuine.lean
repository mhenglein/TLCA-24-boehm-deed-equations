import FrontierResearch.Certificate.Solutions
import FrontierResearch.Certificate.Protocol

/-! The bad reply is realized by a fixed, genuine input. Even allowing
open probes and restricting all yes instances to a single beta class,
termination at every promised equation is impossible. -/
namespace FrontierResearch.Period
open T Rows Existence Diagram

/-- A fixed negative, including against the one-class promise. -/
theorem noCertificate {n c} (hc : Markers (n+2) c) :
    Promise (n+2) (lhs n) (rhs n 1) ∧ ¬ HasSolution (n+2) (lhs n) (rhs n 1) ∧
    ¬ Existence.Certificate (n+2) c (Promise (n+2)) (lhs n) (rhs n 1) := by
  refine ⟨⟨family n 0,family n 1,.inr (negative n)⟩,negative n,?_⟩
  rintro ⟨ss,test⟩
  obtain ⟨k,pr,e⟩ := matchNormalized hc ss
  have a := unique pr n
  exact negative n ((test _ _ ⟨family n 0,family n k,.inl a⟩
    (fun s hs _ => e s hs)).mpr a.existsSolution)

/-- A deterministic run that is correct on the first power cannot be
both terminating and correct at every prime power. -/
theorem obstruction {α : Type} (n) (read : T → T → α → Prop)
    (matchesAt : ∀ ss : List α, ∃ k, Prime k ∧ ∀ s ∈ ss,
      read (lhs n) (rhs n 1) s ↔ read (lhs n) (rhs n k) s)
    (plan : Strategy α) :
    ¬ ∀ p q, Promise (n+2) p q → ∃ b, Stops plan (read p q) [] b ∧
      (b = true ↔ HasSolution (n+2) p q) := by
  intro ok
  obtain ⟨b,t,e⟩ := ok (lhs n) (rhs n 1) ⟨family n 0,family n 1,.inr (negative n)⟩
  obtain ⟨ss,g⟩ := transcript t
  obtain ⟨k,pr,h⟩ := matchesAt ss
  have a := unique pr n
  obtain ⟨z,j,w⟩ := ok (lhs n) (rhs n k) ⟨family n 0,family n k,.inl a⟩
  exact negative n (e.mp ((g _ h z j).trans (w.mpr a.existsSolution)))

/-- Even reading arbitrary simultaneous substitutions does not suffice. -/
theorem arbitraryRows (n : Nat) (plan : Strategy Env) :
    ¬ ∀ p q, Promise (n+2) p q → ∃ b,
      Stops plan (fun s => sub s p ≈β sub s q) [] b ∧
      (b = true ↔ HasSolution (n+2) p q) :=
  obstruction n (fun p q s => sub s p ≈β sub s q) (matchRows n id) plan

/-- Raw encoding on the original sheet. No marker conditions needed. -/
theorem adaptive (n : Nat) (c : Env) (plan : Strategy T) :
    ¬ ∀ p q, Promise (n+2) p q → ∃ b, Stops plan (Enc (n+2) c p q) [] b ∧
      (b = true ↔ HasSolution (n+2) p q) :=
  obstruction n (Enc (n+2) c) (matchRaw n c) plan

theorem adaptiveNormalized {n c} (hc : Markers (n+2) c) (plan : Strategy T) :
    ¬ ∀ p q, Promise (n+2) p q → ∃ b, Stops plan (oracle c p q) [] b ∧
      (b = true ↔ HasSolution (n+2) p q) :=
  obstruction n (oracle c) (matchNormalized hc) plan

end FrontierResearch.Period
