import FrontierResearch.Hierarchy.PointPreserve

/-! If the marker disappears then padding up to the marked
slot was immaterial, even for a subterm with local variables.
No lambda exposure assumption is imposed on that subterm. -/
namespace FrontierResearch.Hierarchy.FinalSlot
open T Rows Trace Plotkin
local infixl:72 " ⬝ " => T.ap

/-- d+1 fresh binders. Only the final argument is marked. -/
def marked (n : Nat) (d : Nat) (p : T) : T :=
  match d with
  | 0 => lam (wk p ⬝ (v (n+1) ⬝ v 0))
  | d+1 => lam (marked (n+1) d (wk p ⬝ v 0))

def padded (d : Nat) (p : T) : T :=
  match d with
  | 0 => eta p
  | d+1 => lam (padded d (wk p ⬝ v 0))

section
variable {n : Nat} {p q : T}

theorem strip (a : Read n p q) (d) :
    Read n (marked n d p) q ∧ Pending n (marked n d p) q := by
  induction d generalizing n p q with
  | zero =>
    have z : Read (n+1) (v 0) (v 0) := .name (Nat.zero_lt_succ _)
    have h := Link.last a.rise z
    have g : Read (n+1) (v (n+1) ⬝ v 0) (v 0) := .eqv (.app .mark z) (identity _)
    exact ⟨.pad (.app a.rise g) h,.under h⟩
  | succ d ih =>
    obtain ⟨e,g⟩ := ih (Link.app a.rise (.name (Nat.zero_lt_succ _)))
    exact ⟨.pad e (.drop g),.under (.drop g)⟩

theorem retain (a : Read n p q) (d) :
    Read n (marked n d p) (padded d q) := by
  induction d generalizing n p q with
  | zero =>
    exact .abs (.app a.rise (.eqv (.app .mark (.name (Nat.zero_lt_succ _))) (identity _)))
  | succ d ih => exact .abs (ih (.app a.rise (.name (Nat.zero_lt_succ _))))

end

/-- Insert finitely many marked blocks in arbitrary contexts.
The last two terms respectively omit or keep those blocks,
with the marker removed. Insertions can be nested. -/
inductive Blocks : Nat → T → T → T → Prop where
  | name {n i} : i < n → Blocks n (v i) (v i) (v i)
  | abs {n p q r} : Blocks (n+1) p q r → Blocks n (lam p) (lam q) (lam r)
  | app {n p q r s t u} : Blocks n p q r → Blocks n s t u →
      Blocks n (p ⬝ s) (q ⬝ t) (r ⬝ u)
  | put {n p q r} (d : Nat) : Blocks n p q r → Blocks n (marked n d p) q (padded d r)

variable {n : Nat} {p q r s : T}

theorem Blocks.same (g : Scope n p) : Blocks n p p p := by
  induction p generalizing n with
  | v => exact .name g
  | lam _ ih => exact .abs (ih g)
  | ap _ _ l r => exact .app (l g.1) (r g.2)

theorem Blocks.readings (h : Blocks n p q r) : Read n p q ∧ Read n p r := by
  induction h with
  | name hi => exact ⟨.name hi,.name hi⟩
  | abs _ ih => exact ⟨.abs ih.1,.abs ih.2⟩
  | app _ _ l r => exact ⟨.app l.1 r.1,.app l.2 r.2⟩
  | put d _ ih => exact ⟨(strip ih.1 d).1,retain ih.2 d⟩

theorem contract (h : Blocks n p q r) (e : p ≈β s) (g : Scope n s) :
    p ≈β q ∧ q ≈β r := by
  obtain ⟨a,b⟩ := h.readings
  have j := a.erase e g
  exact ⟨j,j.symm.trans (b.erase e g)⟩

end FrontierResearch.Hierarchy.FinalSlot
