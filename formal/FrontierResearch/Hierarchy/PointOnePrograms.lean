import FrontierResearch.Hierarchy.PointOneShape
import FrontierResearch.Hierarchy.PointOneTest

/-! Actual encodings with one shared marker list. -/
namespace FrontierResearch.Hierarchy.OneName
open T Plotkin Rows Probe Trace
local infixl:72 " ⬝ " => T.ap

open Program

def Compare (m : Nat) (c : Env) (p q r s : T) (R : Prop → Prop → Prop) (A : Prop) :=
  ((∀ z, Closed z → R (Solves (normalized c p) (normalized c q) z)
      (Solves (normalized c r) (normalized c s) z)) ↔ A) ∧
  ((∀ z, Information.CleanDeed z → R (Solves (normalized c p) (normalized c q) z)
      (Solves (normalized c r) (normalized c s) z)) ↔ A) ∧
  ((∀ z, Closed z → R (Enc m c p q z) (Enc m c r s z)) ↔ A) ∧
  ((∀ z, Information.CleanDeed z → R (Enc m c p q z) (Enc m c r s z)) ↔ A)

theorem transfer {m c p q r s} (hc : Markers m c)
    (a : Input m p) (b : Input m q) (d : Input m r) (e : Input m s)
    {R : Prop → Prop → Prop} {A : Prop}
    (h : (∀ z, Closed z → R (Solves (normalized c p) (normalized c q) z)
      (Solves (normalized c r) (normalized c s) z)) ↔ A) : Compare m c p q r s R A := by
  have g := (Information.sameViews hc hc a b d e R).trans h
  simp only [Compare,Diagram.codes hc a b,Diagram.codes hc d e]
  exact ⟨h,g,h,g⟩

theorem withReverse {p q r s c} {A : Prop} (f : EncodedInclusion c p q r s ↔ A)
    (g : EncodedInclusion c r s p q) :
    (∀ z, Closed z → (Solves (normalized c p) (normalized c q) z ↔
      Solves (normalized c r) (normalized c s) z)) ↔ A :=
  ⟨fun t => f.mp (fun z l => (t z l).mp),fun t z l => ⟨f.mpr t z l,g z l⟩⟩

abbrev Implies (a b : Prop) := a → b

def Comparisons (n c h A) :=
  EncodedInclusion c (source n h) (target n h) (prem n) (expanded n) ∧
  EncodedInclusion c (first n h) (third n h) (first n h) (secondSide n h) ∧
  Compare (n+1) c (prem n) (clean n) (source n h) (target n h) Implies A ∧
  Compare (n+1) c (prem n) (expanded n) (source n h) (target n h) Implies A ∧
  Compare (n+1) c (prem n) (expanded n) (source n h) (target n h) Iff A ∧
  Compare (n+1) c (first n h) (secondSide n h) (first n h) (third n h) Implies A ∧
  Compare (n+1) c (first n h) (secondSide n h) (first n h) (third n h) Iff A

theorem encoded {u w} (a : Closed u) (l : Closed w) {n c} (hc : Markers (n+1) c) :
    Comparisons n c (test u w) (UniversalTest u w) := by
  let h := test u w
  have hi := Nat.lt_succ_self n
  obtain ⟨⟨⟨i,_⟩,_⟩,⟨⟨j,_⟩,_⟩,⟨⟨k,_⟩,_⟩,⟨⟨r,_⟩,_⟩,⟨⟨s,_⟩,_⟩,⟨⟨f,_⟩,_⟩,⟨⟨g,_⟩,_⟩,⟨⟨t,_⟩,_⟩⟩ :=
    promises (closedTest a l) n
  have back := (relation hc r s i k).mpr (fun _ cs => (evaluate a l (cs n hi)).1)
  have rev := (relation hc f t f g).mpr (fun _ cs => (evaluate a l (cs n hi)).2.1)
  have fixedClean : EncodedInclusion c (prem n) (clean n) (source n h) (target n h) ↔
      UniversalTest u w := by
    rw [relation hc i j r s]
    constructor
    · intro all x cx
      obtain ⟨v,_,_,z,_⟩ := witness a l n x
      exact z.mp (all _ (fun _ _ => supplyClosed cx) v)
    · exact fun all _ cs e => ((evaluate a l (cs n hi)).2.2 all).1 (.inl e)
  have fixedEta : EncodedInclusion c (prem n) (expanded n) (source n h) (target n h) ↔
      UniversalTest u w := by
    rw [relation hc i k r s]
    constructor
    · intro all x cx
      obtain ⟨_,v,_,z,_⟩ := witness a l n x
      exact z.mp (all _ (fun _ _ => supplyClosed cx) v)
    · exact fun all _ cs e => ((evaluate a l (cs n hi)).2.2 all).1 (.inr e)
  have both : EncodedInclusion c (first n h) (secondSide n h) (first n h) (third n h) ↔
      UniversalTest u w := by
    rw [relation hc f g f t]
    constructor
    · intro all x cx
      obtain ⟨_,_,v,_,z⟩ := witness a l n x
      exact z.mp (all _ (fun _ _ => supplyClosed cx) v)
    · exact fun all _ cs => ((evaluate a l (cs n hi)).2.2 all).2
  exact ⟨back,rev,transfer hc i j r s fixedClean,transfer hc i k r s fixedEta,
    transfer hc i k r s (withReverse fixedEta back),transfer hc f g f t both,
    transfer hc f g f t (withReverse both rev)⟩

end FrontierResearch.Hierarchy.OneName
