import FrontierResearch.Interpret

/-! To generate the stream, enumerate entire clean neutral bodies.
Its left sample is a literal history. Its right sample is an atom for
ordinary substitution, protected by the residual binders. -/
namespace FrontierResearch.Commands
open T Diagram Observe
local infixl:72 " ⬝ " => T.ap

structure Listing where
  body : Env
  good : ∀ i, Neutral (body i) ∧ EtaFree (body i)
  covers : ∀ p, Neutral p → EtaFree p → ∃ i, body i = p

def lhs (s : Alphabet) (n : Nat) (σ : Env) (l : Listing) : Env :=
  fun i => (canvas s n σ (l.body i) 0).2

def rhs (n : Nat) (σ : Env) (l : Listing) : Env :=
  fun i => atom (wrap n (sub σ (l.body i)))

noncomputable def context (s : Alphabet) (n : Nat) (σ : Env) (l : Listing) : Context :=
  ⟨s,n,fun i => name (sub σ (l.body i))⟩

variable {s : Alphabet} {n : Nat} {σ : Env} {l : Listing}

theorem substituted (cl : ∀ i, Scope n (σ i)) (p) : Scope n (sub σ p) :=
  let ⟨_,j⟩ := finiteScope p
  scopeSub j (fun i _ => cl i)

theorem valid (cl : ∀ i, Scope n (σ i)) :
    Samples (context s n σ l) (lhs s n σ l) (rhs n σ l) := by
  intro d i
  let c := context s n σ l
  have j := history (c:=c) cl (l.good i).1 (l.good i).2
  refine ⟨j.2.2 d,?_⟩
  have m := substituted cl (l.body i)
  change Has c d .datum (atom (wrap n (sub σ (l.body i)))) (unit (label d (name _)))
  rw [← namedWrap (c:=c) m]
  exact .atom ((scopeWrap ..).mpr m) (.refl _)

def Works (s : Alphabet) (n : Nat) (σ : Env) (l : Listing) :=
  Rules s (lhs s n σ l) (rhs n σ l)

theorem stateCongr (s : Alphabet) {p q} (h : p ≈β q) : state s p ≈β state s q := by
  have f : H s 0 (atom p) ≈β H s 0 (atom q) :=
    (((Conv.refl _).app ((Conv.refl _).app h)).app (.refl _)).app (.refl _)
  exact (((Conv.refl _).app f).app (.refl _)).app (.refl _)

theorem replay (r : Works s n σ l) (cl : ∀ i, Scope n (σ i))
    {p} (h : Neutral p) (e : EtaFree p) :
    sub (assignment s n σ) p ≈β state s (wrap n (sub σ p)) := by
  obtain ⟨i,rfl⟩ := l.covers p h e
  apply Conv.trans (exposed (d:=0) r cl h.2)
  have mode : (canvas s n σ (l.body i) 0).1 ≠ 0 :=
    (history (c:=context s n σ l) cl h e).1
  rw [shown,if_neg mode]
  have eq := Rules.identify r i
  exact (((Conv.refl _).app eq).app (.refl _)).app (.refl _)

/-- No finiteness assumption on the family of input bodies. -/
theorem transfer (r : Works s n σ l) (cl : ∀ i, Scope n (σ i))
    {p q} (hp : Neutral p) (ep : EtaFree p) (hq : Neutral q) (eq : EtaFree q) :
    sub (assignment s n σ) p ≈β sub (assignment s n σ) q ↔ sub σ p ≈β sub σ q := by
  rw [changeSides (replay r cl hp ep) (replay r cl hq eq)]
  have u := substituted cl p
  have w := substituted cl q
  constructor
  · intro e
    have i := reflect (c:=context s n σ l) r (valid cl)
      ((scopeWrap ..).mpr u) ((scopeWrap ..).mpr w) e
    exact (reopen u).symm.trans (i.trans (reopen w))
  · intro e
    exact stateCongr s ((wrap_iff ..).mpr e)

end FrontierResearch.Commands
