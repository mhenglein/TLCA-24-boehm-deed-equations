import FrontierResearch.Certificate.Family

/-! A deterministic strategy can use the entire history, with no
effectiveness condition. There is no well-foundedness assumption on it.
A finite derivation is required only for the actual replies. -/
namespace FrontierResearch.Period
open T Rows Existence Diagram Universal

abbrev Strategy (α : Type) := List Bool → Sum α Bool

inductive Stops {α : Type} (plan : Strategy α) (reply : α → Prop) :
    List Bool → Bool → Prop where
  | done : plan history = .inr result → Stops plan reply history result
  | ask : plan history = .inl query → (bit = true ↔ reply query) →
      Stops plan reply (bit::history) result → Stops plan reply history result

/-- Only the queries asked on this run constrain a second terminating run. -/
theorem transcript {α : Type} {plan : Strategy α} {reply history answer}
    (h : Stops plan reply history answer) :
    ∃ ss : List α, ∀ g, (∀ s ∈ ss, reply s ↔ g s) →
      ∀ b, Stops plan g history b → answer = b := by
  induction h with
  | done a =>
    refine ⟨[],?_⟩
    intro g _ b j
    cases j with
    | done w => exact Sum.inr.inj (a.symm.trans w)
    | ask w => cases a.symm.trans w
  | @ask history query bit answer a e _ ih =>
    obtain ⟨ss,t⟩ := ih
    refine ⟨query::ss,?_⟩
    intro g same b j
    cases j with
    | done w => cases a.symm.trans w
    | @ask _ r z _ w f l =>
      have eq := Sum.inl.inj (a.symm.trans w)
      subst r
      have iff := (e.trans (same query (by simp))).trans f.symm
      have hz : bit = z := by cases bit <;> cases z <;> simp_all
      subst z
      exact t g (fun s hs => same s (List.mem_cons_of_mem _ hs)) b l

/-- A query may even be an arbitrary simultaneous substitution. -/
theorem matchRows {α : Type} (n : Nat) (σ : α → Env) (ss : List α) :
    ∃ k, Prime k ∧ ∀ s ∈ ss,
      (sub (σ s) (lhs n) ≈β sub (σ s) (rhs n 1) ↔
       sub (σ s) (lhs n) ≈β sub (σ s) (rhs n k)) := by
  obtain ⟨k,h,g⟩ := primeMatch
    (fun s => stepper (σ s (n+1)) (sub (σ s) (spine n)))
    (fun s => base (σ s (n+1)) (sub (σ s) (spine n))) ss
  refine ⟨k,h,?_⟩
  intro s hs
  rw [rowEq,rowEq]
  exact g s hs

theorem matchRaw (n : Nat) (c : Env) (ss : List T) :
    ∃ k, Prime k ∧ ∀ s ∈ ss,
      Enc (n+2) c (lhs n) (rhs n 1) s ↔ Enc (n+2) c (lhs n) (rhs n k) s := by
  obtain ⟨k,pr,h⟩ := matchRows n (fun s i => ap s (c i)) ss
  have a (j : Nat) (s : T) := encoded (m:=n+2) (c:=c) (p:=lhs n)
    (s:=s) (a:=fun i => ap s (c i)) (family n 0).1.1 (family n j).1.1 (fun _ _ => .refl _)
  exact ⟨k,pr,fun s hs => (a 1 s).trans ((h s hs).trans (a k s).symm)⟩

theorem matchNormalized {n c} (hc : Markers (n+2) c) (ss : List T) :
    ∃ k, Prime k ∧ ∀ s ∈ ss,
      oracle c (lhs n) (rhs n 1) s ↔ oracle c (lhs n) (rhs n k) s := by
  obtain ⟨k,pr,h⟩ := matchRaw n c ss
  have a (j : Nat) (s : T) := codes (p:=lhs n) hc (family n 0).1.1 (family n j).1.1 s
  exact ⟨k,pr,fun s hs => (a 1 s).symm.trans ((h s hs).trans (a k s))⟩

end FrontierResearch.Period
