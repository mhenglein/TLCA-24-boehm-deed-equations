import FrontierResearch.Hierarchy.PointObstructed

/-! Erasure certificates at an arbitrary fixed expansion depth.
All conclusions use beta alone. -/
namespace FrontierResearch.Hierarchy.Saturation
open T Trace ContextTest Seeds Erasure Permanent

def Comparison (d n : Nat) (p q : T) :=
  ∃ k, ∃ σ τ : Env, ∃ r s, Hard σ ∧ Beyond k d n σ ∧ (∀ i, i < k → σ i = τ i) ∧
    p ≈β sub σ r ∧ q ≈β sub σ s ∧ BetaEta.Eqv r s ∧ sub τ r ≈β sub τ s

inductive Cert (d : Nat) : Nat → T → T → Prop where
  | known {n p q} : p ≈β q → Cert d n p q
  | full {n p q} : Comparison d n p q → Cert d n p q
  | bind {n p q r s} : p ≈β lam r → q ≈β lam s → Cert d (n+1) r s → Cert d n p q

variable {d n m k i : Nat} {p q a b r s t : T} {A : Laws}

theorem Comparison.sound (h : Comparison d n p q) (g : Fills d n p) : p ≈β q := by
  obtain ⟨k,σ,τ,r,s,u,b,e,a,c,l,f⟩ := h
  obtain ⟨_,i,j⟩ := g
  have x := erase (p:=r) u b ⟨_,a.symm.trans i,j⟩
  have y := (changeSyntax l k).mp x
  exact a.trans ((ContextTest.refill x e).trans (f.trans ((ContextTest.refill y e).symm.trans c.symm)))

theorem Full.run (h : Full d n p) (e : Run m p q) : Full d n q := by
  induction e with
  | nil => exact h
  | step a _ ih => exact ih (h.step a)

theorem Cert.sound (h : Cert d n p q) (g : Fills d n p) : p ≈β q := by
  induction h with
  | known e => exact e
  | full e => exact e.sound g
  | bind a b _ ih =>
    obtain ⟨_,e,j⟩ := g
    obtain ⟨_,_,_,u,v'⟩ := a.symm.trans e
    obtain ⟨_,rfl,r⟩ := peelLam u
    have w := ih ⟨_,r.conv,(j.run v').body⟩
    exact a.trans (w.abs.trans b.symm)

theorem freeCertified (f : Frozen t) (a : At A (fstTest t)) (b : At A (sndTest t))
    (c : ∀ {i u v}, HighUse d A i u v → Cert d i u v)
    (e : Deriv A n (putAll (copies d (v n)) p) (putAll (copies d (v n)) q)) (x) :
    putAll x p ≈β putAll x q :=
  freeAtDepth f a b (fun h => (c h).sound) e x

end FrontierResearch.Hierarchy.Saturation
