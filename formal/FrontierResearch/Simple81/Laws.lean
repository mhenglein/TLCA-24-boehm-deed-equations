import FrontierResearch.Simple81.Expand

/-! The two open laws and the one closed reading of the first slot
that reproduces both with Ω in the final slot. -/
namespace FrontierResearch.Simple81
open T Trace Plotkin
local infixl:72 " ⬝ " => T.ap

def tripleCall (x r s t : T) := call (call (call (tr x) (box r)) (box s)) (box t)
def reader (x : T) := wrap 3 (tripleCall x (v 2) (v 1) (v 0))

theorem readerClosed {x} (hx : Closed x) : Closed (reader x) := by
  apply (scopeWrap ..).mpr
  have h := bigger (trScope hx) 3
  simp [tripleCall,call,box,dispatch,raw,konst,second,h]

theorem readerRun {x} (hx : Closed x) (r s t) :
    reader x ⬝ r ⬝ s ⬝ t ≈β tripleCall x r s t := by
  have h := full 3 (tripleCall x (v 2) (v 1) (v 0)) (push t (push s (one r)))
  simp only [tripleCall,subCall,subBox,fixed (trScope hx)] at h
  exact h

theorem codeTriple {x r s t a b c i} (hx : Closed x)
    (hr : code i r ≈β box a) (hs : code i s ≈β box b) (ht : code i t ≈β box c) :
    code i (x ⬝ r ⬝ s ⬝ t) ≈β reader x ⬝ a ⬝ b ⬝ c := by
  simp only [codeApp,codeFixed hx]
  exact (callCongr (callCongr (callCongr (.refl _) hr) hs) ht).trans (readerRun hx ..).symm

/-- Under λu the final prefix variable is now at index 1.
The false side starts with a u bᵢ, the true side with a bᵢ u. -/
def test (right : Bool) (i j : Nat) (a b : T) :=
  let p := if right then a ⬝ expand i b ⬝ v 0 else a ⬝ v 0 ⬝ expand i b
  p ⬝ (v 0 ⬝ expand j b)

/-- Under λr t s the arguments are r,s,t and t,s,r. -/
def swapTest (right : Bool) (a : T) :=
  if right then a ⬝ v 1 ⬝ v 0 ⬝ v 2 else a ⬝ v 2 ⬝ v 0 ⬝ v 1

def Laws (a b : T) (i j k l : Nat) :=
  test false i j a b ≈β test true k l a b ∧ swapTest false a ≈β swapTest true a

theorem codeTest {x} (hx : Closed x) (side i j) :
    code 1 (test side i j x (v 1)) ≈β test side i j (reader x) loop := by
  have u : code 1 (v 0) ≈β box (v 0) := .refl _
  have z : code 1 (v 0 ⬝ expand j (v 1)) ≈β box (v 0 ⬝ expand j loop) :=
    (callCongr u (codeExpand ..)).trans ((callBox ..).trans
      (boxCongr ((Conv.refl _).app (rawBox _))))
  cases side with
  | false => exact codeTriple hx u (codeExpand ..) z
  | true => exact codeTriple hx (codeExpand ..) u z

theorem codeSwap {x} (hx : Closed x) (side) :
    code 3 (swapTest side x) ≈β swapTest side (reader x) := by
  have r : code 3 (v 2) ≈β box (v 2) := .refl _
  have s : code 3 (v 0) ≈β box (v 0) := .refl _
  have t : code 3 (v 1) ≈β box (v 1) := .refl _
  cases side with
  | false => exact codeTriple hx r s t
  | true => exact codeTriple hx t s r

theorem lawsIff {x} (hx : Closed x) (i j k l) :
    Laws (reader x) loop i j k l ↔ Laws x (v 1) i j k l :=
  and_congr
    ((changeSides (codeTest hx ..) (codeTest hx ..)).symm.trans (codeIff ..))
    ((changeSides (codeSwap hx ..) (codeSwap hx ..)).symm.trans (codeIff ..))

end FrontierResearch.Simple81
