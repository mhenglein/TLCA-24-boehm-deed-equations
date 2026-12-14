import FrontierResearch.Hierarchy.PointMixed
import FrontierResearch.Hierarchy.PointSlot
import FrontierResearch.Hierarchy.PointEdges

/-! The guarded test of C087. The three parameters are present
literally outside the conditional merger. -/
namespace FrontierResearch.Hierarchy.Diagonal
open T Plotkin Rows Trace Merge
open OpenLaw (wkCongr)
local infixl:72 " ⬝ " => T.ap

def compareAt (p q r t : T) := whenEqual (p ⬝ q) r p (eta p) t
def check (p q r t : T) :=
  whenEqual (compareAt p q r p) (compareAt p q r (eta p)) ident (lam ident) t
def fields (p q r t : T) := lam (v 0 ⬝ wk p ⬝ wk q ⬝ wk r ⬝ wk t)
def token (p q r t : T) := tag 0 ⬝ fields p q r (check p q r t)
def AllowedAt (p q r : T) := p ≈β eta p ∨ p ⬝ q ≈β r

variable {p q r t x y z u : T}

theorem subToken (σ p q r t) : sub σ (token p q r t) =
    token (sub σ p) (sub σ q) (sub σ r) (sub σ t) := by
  simp only [token,fields,sub,throughWk,check,compareAt,subWhenEqual,subEta,
    fixed (tagClosed 0)]
  rfl

theorem unshift (e : wk p ≈β wk q) : p ≈β q := by
  have h := e.inst (one ident)
  rwa [dropWk,dropWk] at h

theorem components (e : fields p q r t ≈β fields x y z u) :
    p ≈β x ∧ q ≈β y ∧ r ≈β z ∧ t ≈β u := by
  have a := rigidVar 0
  have b := (wrap_iff 1 _ _).mp e
  have f (x y z) := rigidApp (rigidApp (rigidApp a x) y) z
  obtain ⟨g,h⟩ := cancel (f _ _ _) (f _ _ _) b
  obtain ⟨i,j⟩ := cancel (rigidApp (rigidApp a _) _) (rigidApp (rigidApp a _) _) g
  obtain ⟨k,l⟩ := cancel (rigidApp a _) (rigidApp a _) i
  exact ⟨unshift (cancel a a k).2, unshift l, unshift j, unshift h⟩

theorem tokenParams (e : token p q r t ≈β token x y z u) :
    p ≈β x ∧ q ≈β y ∧ r ≈β z := by
  obtain ⟨a,b,c,_⟩ := components ((Merge.label 0 _ _).mp e)
  exact ⟨a,b,c⟩

theorem tokenCongr (a : p ≈β x) (b : q ≈β y) (c : r ≈β z) (d : t ≈β u) :
    token p q r t ≈β token x y z u := by
  let σ := push t (push r (push q (one p)))
  let τ := push u (push z (push y (one x)))
  have h : ∀ i, σ i ≈β τ i := by
    intro i
    match i with
    | 0 => exact d
    | 1 => exact c
    | 2 => exact b
    | 3 => exact a
    | _+4 => exact .refl _
  obtain ⟨_,s⟩ := Diagram.finiteScope (token (v 3) (v 2) (v 1) (v 0))
  have e := subCongr s (fun i _ => h i)
  rw [subToken,subToken] at e
  exact e

theorem trigger (p q r) :
    compareAt p q r p ≈β compareAt p q r (eta p) ↔ AllowedAt p q r := by
  rw [compareAt,compareAt,condition]
  exact ⟨fun h => h.imp_right And.left,fun h =>
    Or.imp_right (fun g => ⟨g,.inl ⟨.refl _,.refl _⟩⟩) h⟩

theorem response (p q r t u) :
    token p q r t ≈β token p q r u ↔
      t ≈β u ∨ AllowedAt p q r ∧ Across ident (lam ident) t u := by
  rw [← trigger,← condition]
  constructor
  · intro h
    exact (components ((Merge.label 0 _ _).mp h)).2.2.2
  · intro h
    exact (Conv.refl _).app (((Conv.refl _).app (wkCongr h)).abs)

theorem answer (p q r) :
    token p q r ident ≈β token p q r (lam ident) ↔ AllowedAt p q r := by
  rw [response]
  have h : ¬ ident ≈β lam ident := by
    intro e
    have g := uniqueNF (p:=ident) (q:=lam ident) trivial trivial e
    contradiction
  exact ⟨fun g => (g.resolve_left h).1,
    fun g => .inr ⟨g,.inl ⟨.refl _,.refl _⟩⟩⟩

end FrontierResearch.Hierarchy.Diagonal
