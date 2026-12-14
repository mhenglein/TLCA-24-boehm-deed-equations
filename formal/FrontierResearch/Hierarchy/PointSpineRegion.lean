import FrontierResearch.Hierarchy.PointUndoPad
import FrontierResearch.Hierarchy.PointUbiquity

/-! To check an assumption at the distinguished name, it is
enough to check its instantiation at a long expansion, and two
ordinary closed instances. -/
namespace FrontierResearch.Hierarchy.Saturation
open T Trace Interpolate Permanent ContextTest

def At (A : Laws) (x : T) := ∀ {p q}, A p q → putAll x p ≈β putAll x q

def Fills (d n : Nat) (p : T) := ∃ t, p ≈β t ∧ Full d n t

inductive HighUse (d : Nat) (A : Laws) (n : Nat) : T → T → Prop where
  | base {p q} : (A p q ∨ A q p) →
      HighUse d A n (putAll (wide d (v n)) p) (putAll (wide d (v n)) q)
  | more {p q} : HighUse d A n p q → (t : T) → HighUse d A n (ap p t) (ap q t)

def Local (d : Nat) (A : Laws) := ∀ {n p q}, HighUse d A n p q → Fills d n p → p ≈β q

variable {d n m k i : Nat} {p q a b r s t : T} {A : Laws}

theorem atSub (n t p) : sub (put n t) (ContextTest.atName n p) = putAll t p := by
  simp only [ContextTest.atName,putAll,subSub,sub,put,↓reduceIte]

theorem useAt (a : At A t) (u : Use A n p q) : Agrees n p q t := by
  induction u with
  | base h =>
    rw [Agrees,atSub,atSub]
    exact h.elim (fun e => a e) (fun e => (a e).symm)
  | more _ _ ih => exact Conv.app ih (.refl _)

theorem useWide (u : Use A n p q) :
    HighUse d A n (sub (widen d n) p) (sub (widen d n) q) := by
  induction u with
  | base h => rw [widen,atSub,atSub]; exact .base h
  | more _ _ ih => exact .more ih _

theorem atNormal (f : Frozen t) (a : At A (fstTest t)) (b : At A (sndTest t))
    (u : Use A n p q) (j : p ≈β r) (g : Normal r) : p ≈β q := by
  apply Classical.byContradiction
  intro z
  have x := (tests f z (useAt a u) (useAt b u)).1.move j
  obtain ⟨_,_,e,l⟩ := x
  have h : ∀ {i v w}, Run i v w → Normal v → Normal w := by
    intro i v w h
    induction h with
    | nil => exact id
    | step k _ ih => exact fun z => ih ((still z k).symm ▸ z)
  exact f.abnormal ((l .nil).normal (h e g))

theorem allUses (f : Frozen t) (a : At A (fstTest t)) (b : At A (sndTest t))
    (c : Local d A) : Check (region d) A := by
  intro n p q u g
  obtain ⟨r,j,k⟩ := g
  rcases k with w | ⟨i,rfl⟩
  · have e := (j.inst (widen d n)).trans w.undo
    exact forced ⟨r,j,w⟩ (c (useWide u) ⟨r,e,w⟩)
  · exact atNormal f a b u j (copyNormal ..)

end FrontierResearch.Hierarchy.Saturation
