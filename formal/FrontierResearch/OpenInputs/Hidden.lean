import FrontierResearch.OpenInputs.Classification

/-! A length-independent rule and its boundary. -/
namespace FrontierResearch.OpenInputs
open T Arities
local infixl:72 " ⬝ " => T.ap

/-- The right side uses only the observed set, the first marker and
the test domain. At zero even the first marker can be arbitrary. -/
theorem hiddenDiagonal {m k extra c p q x}
    (ok : m ≤ 1 ∨ extra = true) (hc : Markers m (slots (m-1) c))
    (hp : Input (m+k) p) (hq : Input (m+k) q) (hx : Closed x) :
    Solves (wrap m p) (wrap m q) x ↔
      ∀ s, Tests k extra s → s ⬝ c 0 ≈β x →
        Solves (coded m c p) (coded m c q) s := by
  have const : Tests k extra (lam x) := .inl (Plotkin.bigger hx _)
  have read : lam x ⬝ c 0 ≈β x := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed hx]
    exact .refl _
  cases m with
  | zero =>
    have z s := zeroZero hp.2 hq.2 c s x
    exact ⟨fun h s _ _ => (z s).mpr h,fun j => (z _).mp (j _ const read)⟩
  | succ n =>
    constructor
    · intro h s _ e
      have j : s ⬝ slots n c n ≈β x := by rwa [slots,Nat.sub_self]
      exact necessary h j
    · intro h
      rcases ok with small | rfl
      · have e : n = 0 := by omega
        subst n
        exact (unaryTest hx c p q).mp (h _ const read)
      · obtain ⟨s,hs,first,test⟩ := diagonalTest (d:=n) hc hx k
        exact (test p q hp hq).mpr (h s hs first)

/-- At every diagonal length and every gap length, take the same
free body a. The wrapper on every side converts to λs.a. -/
theorem constantBody (m : Nat) (c : Env) :
    Clean 1 m (v m) ∧ coded m c (v m) ≈β lam (v 1) := by
  have clean : EtaFree (wrap m (v m)) := by
    apply (Universal.countZero _).mp
    rw [Universal.countWrap (t:=v m) (by rfl)]
    rfl
  refine ⟨⟨by simp [Input,Neutral,Head],clean⟩,?_⟩
  apply (displayCode ..).trans
  have e : openSlots m (slots (m-1) c) m = v 1 := by
    unfold openSlots
    simpa only [Nat.zero_add] using fillAbove m 0
      (fun i => v 0 ⬝ Trace.wk (slots (m-1) c i)) (fun i => v (i+1))
  rw [sub,e]
  exact .refl _

/-- Even all open observations cannot distinguish these two ordered pairs. -/
theorem hiddenClash (m n : Nat) (c : Env) :
    (∀ s, Solves (coded m c (v m)) (coded m c (v m)) s ∧
      Solves (coded 0 c (v 0)) (coded (n+2) c (v (n+2))) s) ∧
    (∀ x, Solves (wrap m (v m)) (wrap m (v m)) x ∧
      ¬ Solves (v 0) (wrap (n+2) (v (n+2))) x) :=
  ⟨fun _ => ⟨.refl _,((constantBody 0 c).2.trans (constantBody (n+2) c).2.symm).app (.refl _)⟩,
    fun _ => ⟨.refl _,gap (by simp [Neutral,Head]) _ _ _⟩⟩

end FrontierResearch.OpenInputs
