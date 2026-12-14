import FrontierResearch.Hierarchy.PointOrbit
import FrontierResearch.Queue

/-! A rigid injective encoding of two arbitrary terms. Equality inside
the pair is recognizable from the outside by a fixed point equation. -/
namespace FrontierResearch.Hierarchy.Rotation
open T Programs Rows
local infixl:72 " ⬝ " => T.ap

def swap := lam (put (snd (v 0)) (fst (v 0)))
def sealedPair (x y) := roll swap (put x y)

theorem subSealed (σ x y) :
    sub σ (sealedPair x y) = sealedPair (sub σ x) (sub σ y) := by
  rw [sealedPair,subRoll,subPut]
  rfl

theorem swapData (x y) : swap ⬝ put x y ≈β put y x := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  exact putCongr (Programs.right ..) (Programs.left ..)

theorem putFields {a b c d} (h : put a b ≈β put c d) : a ≈β c ∧ b ≈β d :=
  ⟨(Programs.left ..).symm.trans ((fstCongr h).trans (Programs.left ..)),
    (Programs.right ..).symm.trans ((sndCongr h).trans (Programs.right ..))⟩

theorem iterConv (f) {x y} (e : x ≈β y) (i) : iter f x i ≈β iter f y i := by
  induction i with
  | zero => exact e
  | succ _ ih => exact (Conv.refl _).app ih

theorem restore {a b c d} (i) (h : iter swap (put a b) i ≈β iter swap (put c d) i) :
    a ≈β c ∧ b ≈β d := by
  induction i generalizing a b c d with
  | zero => exact putFields h
  | succ i ih =>
    rw [← shifted,← shifted] at h
    have j := (changeSides (iterConv swap (swapData ..) i) (iterConv swap (swapData ..) i)).mp h
    exact (ih j).symm

theorem sealedIff (a b c d) :
    sealedPair a b ≈β sealedPair c d ↔ a ≈β c ∧ b ≈β d := by
  constructor
  · intro h
    obtain ⟨_,i,k⟩ := (exactOrbit ..).mp h
    exact restore i k
  · rintro ⟨h,k⟩
    exact change (.refl _) (putCongr h k)

theorem turn (a b) : sealedPair a b ≈β tag 0 ⬝ sealedPair b a :=
  (expand ..).trans ((Conv.refl _).app (change (.refl _) (swapData ..)))

def Returns (p) := p ≈β tag 0 ⬝ p

theorem returnIff (a b) : Returns (sealedPair a b) ↔ a ≈β b := by
  rw [Returns,changeSides (turn a b) (Conv.refl _),Merge.label,sealedIff]
  exact ⟨And.right,fun h => ⟨h.symm,h⟩⟩

theorem returnsConv {x y} (e : x ≈β y) : Returns x ↔ Returns y :=
  changeSides e ((Conv.refl _).app e)

theorem sealedRigid (a b) : Rigid (sealedPair a b) := rigid _ _

end FrontierResearch.Hierarchy.Rotation
