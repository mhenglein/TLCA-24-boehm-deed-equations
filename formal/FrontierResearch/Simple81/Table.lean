import FrontierResearch.Simple81.Lower

/-! E003. Two actual deeds test the two features of any given vector.
A feature difference certifies non-inclusion in both directions. -/
namespace FrontierResearch.Simple81
open T Information

structure Vector where
  i : Nat
  j : Nat
  k : Nat
  l : Nat
  deriving DecidableEq

namespace Vector
def inner (v : Vector) := if v.j = v.l then none else some (v.j,v.l)
def mask (v : Vector) : Vector := ⟨Mask.digit v.i,Mask.digit v.j,Mask.digit v.k,Mask.digit v.l⟩
def accepts (v : Vector) (n : Nat) (c : Env) := encodedBit n c v.i v.j v.k v.l

theorem innerEq (v w : Vector) : v.inner = w.inner ↔
    (v.j = w.j ∧ v.l = w.l) ∨ (w.j = w.l ∧ v.j = v.l) := by
  unfold inner
  split <;> split <;> simp <;> omega

theorem maskEq (v w : Vector) : v.mask = w.mask ↔
    (Mask.digit v.i = Mask.digit w.i ∧ Mask.digit v.j = Mask.digit w.j) ∧
    (Mask.digit v.k = Mask.digit w.k ∧ Mask.digit v.l = Mask.digit w.l) := by
  simp [mask,and_assoc]

/-- Both witnesses are closed η-free deeds. The raw code is used.
Within this theorem equal features certify only these two answers. -/
theorem tests {n c} (hc : Markers (n+2) c) (w : Vector) :
    ∃ s t, CleanDeed s ∧ CleanDeed t ∧
      (∀ v : Vector, v.accepts n c s ↔ v.inner = w.inner) ∧
      (∀ v : Vector, v.accepts n c t ↔ v.mask = w.mask) := by
  obtain ⟨a,ca,h⟩ := rigidTarget n w.j w.l
  obtain ⟨b,cb,k⟩ := Mask.target n w.i w.j w.k w.l
  obtain ⟨s,cs,f⟩ := Reading.realize hc
    ⟨install n a loop,fun i _ => installClosed ca Shift.loopClosed n i⟩
  obtain ⟨t,ct,g⟩ := Reading.realize hc
    ⟨install n b Mask.pivot,fun i _ => installClosed cb Mask.shut n i⟩
  refine ⟨s,t,cs,ct,fun v => ?_,fun v => ?_⟩
  · exact (f _ _ (input ..) (input ..)).trans ((h ..).trans (innerEq ..).symm)
  · exact (g _ _ (input ..) (input ..)).trans ((k ..).trans (maskEq ..).symm)

def separates (n : Nat) (c : Env) (v w : Vector) :=
  ∃ s, CleanDeed s ∧ v.accepts n c s ∧ ¬w.accepts n c s

theorem distinguish {n c} (hc : Markers (n+2) c) {v w : Vector}
    (e : ¬(v.inner = w.inner ∧ v.mask = w.mask)) : separates n c v w := by
  obtain ⟨s,t,cs,ct,f,g⟩ := tests hc v
  by_cases j : v.inner = w.inner
  · exact ⟨t,ct,(g v).mpr rfl,fun h => e ⟨j,((g w).mp h).symm⟩⟩
  · exact ⟨s,cs,(f v).mpr rfl,fun h => j ((f w).mp h).symm⟩

def reference : Vector := ⟨0,0,0,1⟩
abbrev survives (v : Vector) := v.inner = reference.inner ∧ v.mask = reference.mask

theorem survivor (v : Vector) : v.survives ↔
    v.j = 0 ∧ v.l = 1 ∧ v.i ≤ 1 ∧ v.k ≤ 1 := by
  rw [survives,innerEq,maskEq]
  simp only [reference,Mask.digit]
  omega

theorem excluded {n c} (hc : Markers (n+2) c) {v : Vector} (e : ¬v.survives) :
    separates n c reference v ∧ separates n c v reference :=
  ⟨distinguish hc (fun h => e ⟨h.1.symm,h.2.symm⟩),distinguish hc e⟩

def all : List Vector :=
  (List.range 3).flatMap fun i =>
  (List.range 3).flatMap fun j =>
  (List.range 3).flatMap fun k =>
  (List.range 3).map fun l => ⟨i,j,k,l⟩

theorem enumeration (v : Vector) :
    v ∈ all ↔ v.i < 3 ∧ v.j < 3 ∧ v.k < 3 ∧ v.l < 3 := by
  obtain ⟨i,j,k,l⟩ := v
  simp [all]
  constructor
  · rintro ⟨_,a,_,b,_,c,_,d,rfl,rfl,rfl,rfl⟩
    exact ⟨a,b,c,d⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨i,a,j,b,k,c,l,d,rfl,rfl,rfl,rfl⟩

theorem counts :
    all.length = 81 ∧
    (all.filter (fun v => v.inner != reference.inner)).length = 72 ∧
    (all.filter (fun v => v.mask != reference.mask)).length = 65 ∧
    (all.filter (fun v => v.inner != reference.inner && v.mask != reference.mask)).length = 60 ∧
    (all.filter (fun v => decide (¬v.survives))).length = 77 ∧
    all.filter (fun v => decide v.survives) =
      [reference,⟨0,0,1,1⟩,⟨1,0,0,1⟩,⟨1,0,1,1⟩] := by decide

end Vector
end FrontierResearch.Simple81
