import FrontierResearch.Hierarchy.PointFixedRows

/-! All eight bodies have a common neutral head. The first three
are independent of both programs and the markers. -/
namespace FrontierResearch.Hierarchy.OneName
open T Plotkin Rows Probe Trace
local infixl:72 " ⬝ " => T.ap

def slot (n) := seat (v n) (Universal.spine n)
def prem (n) := fixedSide (v n) (slot n) (slot n)
def clean (n) := fixedSide (v n) (slot n) ident
def expanded (n) := fixedSide (v n) (slot n) (eta (slot n))
def source (n h) := varying (v n) (slot n) h (slot n)
def target (n h) := varying (v n) (slot n) h (eta (slot n))
def first (n h) := joint (v n) (slot n) h (slot n) (slot n)
def secondSide (n h) := joint (v n) (slot n) h ident (slot n)
def third (n h) := joint (v n) (slot n) h ident (eta (slot n))

theorem subFixed (σ b d x) :
    sub σ (fixedSide b d x) = fixedSide (sub σ b) (sub σ d) (sub σ x) := by
  simp only [fixedSide,key,sub,subIgnore]

theorem subVarying {h} (c : Closed h) (σ b d x) :
    sub σ (varying b d h x) = varying (sub σ b) (sub σ d) h (sub σ x) := by
  simp only [varying,sub,subQuery c]

theorem subJoint {h} (c : Closed h) (σ b d x y) :
    sub σ (joint b d h x y) = joint (sub σ b) (sub σ d) h (sub σ x) (sub σ y) := by
  simp only [joint,sub,subQuery c,subFixed]

theorem subSlot (σ n) : sub σ (slot n) = seat (σ n) (sub σ (Universal.spine n)) := by
  simp only [slot,seat,sub,subIgnore]
  rfl

theorem evaluate {u w} (a : Closed u) (l : Closed w) {σ : Env} {n} (c : Closed (σ n)) :
    let h := test u w
    let bit := sub σ (source n h) ≈β sub σ (target n h)
    let f := sub σ (prem n) ≈β sub σ (clean n)
    let g := sub σ (prem n) ≈β sub σ (expanded n)
    let p := sub σ (first n h) ≈β sub σ (secondSide n h)
    let q := sub σ (first n h) ≈β sub σ (third n h)
    (bit → g) ∧ (q → p) ∧ (UniversalTest u w → (f ∨ g → bit) ∧ (p → q)) := by
  simp only [source,target,prem,clean,expanded,first,secondSide,third,subFixed,subEta,
    subJoint (closedTest a l),subVarying (closedTest a l),sub,subSlot,fixed DeedProbe.safeI.1]
  exact compareAll a l c _

theorem witness {u w} (a : Closed u) (l : Closed w) (n x) :
    let h := test u w
    let σ : Env := fun _ => supply x
    sub σ (prem n) ≈β sub σ (clean n) ∧ sub σ (prem n) ≈β sub σ (expanded n) ∧
      sub σ (first n h) ≈β sub σ (secondSide n h) ∧
      (sub σ (source n h) ≈β sub σ (target n h) ↔ u ⬝ x ≈β w ⬝ x) ∧
      (sub σ (first n h) ≈β sub σ (third n h) ↔ u ⬝ x ≈β w ⬝ x) := by
  simp only [source,target,prem,clean,expanded,first,secondSide,third,subFixed,subEta,
    subJoint (closedTest a l),subVarying (closedTest a l),sub,subSlot,fixed DeedProbe.safeI.1]
  exact challenge a l x _

end FrontierResearch.Hierarchy.OneName
