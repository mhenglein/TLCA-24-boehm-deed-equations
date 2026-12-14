import FrontierResearch.Hierarchy.PointRotationEta

/-! Descend a test on a raw slot to the conditional quotient of that
slot. A positive result means that some representative passed. -/
namespace FrontierResearch.Hierarchy.Windowed
open T Merge Programs
open Rotation (putFields)
local infixl:72 " ⬝ " => T.ap

def same (r s p q x y) := x ≈β y ∨ (r ≈β s ∧ Across p q x y)

def arm (u t) := put t (u ⬝ t)
def first (r s p q u x) := whenEqual r s (arm u p) (arm u q) x
def look (r s p q u v x) :=
  let m := first r s p q u
  whenEqual r s (m (arm v p)) (m (arm v q)) (m x)

variable {r s p q u v x y a b : T}

theorem move {f : T → T} (h : ∀ {a b}, a ≈β b → f a ≈β f b)
    (m : same r s p q x y) : same r s (f p) (f q) (f x) (f y) := by
  rcases m with e|⟨j,⟨e,k⟩|⟨e,k⟩⟩
  · exact .inl (h e)
  · exact .inr ⟨j,.inl ⟨h e,h k⟩⟩
  · exact .inr ⟨j,.inr ⟨h e,h k⟩⟩

theorem armEq (u) (e : a ≈β b) : arm u a ≈β arm u b :=
  putCongr e ((Conv.refl _).app e)

theorem firstEq (e : a ≈β b) : first r s p q u a ≈β first r s p q u b :=
  (condition ..).mpr (.inl e)

theorem respects (u v) (m : same r s p q x y) :
    look r s p q u v (arm u x) ≈β look r s p q u v (arm u y) ∧
    look r s p q u v (arm v x) ≈β look r s p q u v (arm v y) := by
  constructor
  · exact (condition ..).mpr (.inl ((condition ..).mpr (move (armEq u) m)))
  · exact (condition ..).mpr (move (f:=fun z => first r s p q u (arm v z))
      (fun k => firstEq (armEq v k)) m)

theorem unlabel (e : arm u x ≈β arm v y) : x ≈β y ∧ u ⬝ y ≈β v ⬝ y := by
  obtain ⟨a,b⟩ := putFields e
  exact ⟨a,((Conv.refl u).app a.symm).trans b⟩

theorem meetFirst (e : first r s p q u (arm u x) ≈β first r s p q u (arm v y)) :
    same r s p q x y ∧ u ⬝ y ≈β v ⬝ y := by
  rcases (condition ..).mp e with h|⟨d,⟨j,k⟩|⟨j,k⟩⟩
  · exact ⟨.inl (unlabel h).1,(unlabel h).2⟩
  · exact ⟨.inr ⟨d,.inl ⟨(putFields j).1,(putFields k).1⟩⟩,(unlabel k.symm).2⟩
  · exact ⟨.inr ⟨d,.inr ⟨(putFields j).1,(putFields k).1⟩⟩,(unlabel k.symm).2⟩

theorem quotientTest (r s p q u v t) :
    look r s p q u v (arm u t) ≈β look r s p q u v (arm v t) ↔
      ∃ y, same r s p q t y ∧ u ⬝ y ≈β v ⬝ y := by
  constructor
  · intro e
    rcases (condition ..).mp e with h|⟨_,⟨h,_⟩|⟨h,_⟩⟩
    · exact ⟨_,meetFirst h⟩
    · exact ⟨_,meetFirst h⟩
    · exact ⟨_,meetFirst h⟩
  · rintro ⟨y,m,e⟩
    obtain ⟨a,b⟩ := respects u v m
    exact a.trans (((condition ..).mpr (.inl
      (firstEq (putCongr (.refl y) e)))).trans b.symm)

theorem substituted (σ r s p q u v x t) :
    sub σ (look r s p q u v (arm x t)) =
    look (sub σ r) (sub σ s) (sub σ p) (sub σ q) (sub σ u) (sub σ v)
      (arm (sub σ x) (sub σ t)) := by
  simp only [look,first,arm,subPut,subWhenEqual,sub]

end FrontierResearch.Hierarchy.Windowed
