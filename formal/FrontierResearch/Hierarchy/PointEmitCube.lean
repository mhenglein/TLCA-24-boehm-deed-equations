import FrontierResearch.Hierarchy.PointMaterial

/-! One finite program emits the next waiting commands. Subtrees
are selected by literal projections. No data operation evaluates
the terms carried in the vector. -/
namespace FrontierResearch.Hierarchy.Binary
open T Budget Program Realizers Rows Trace
local infixl:72 " ⬝ " => T.ap
attribute [local instance] material truth

def frame (p : T) (k n : Nat) (a b z : T) :=
  p ⬝ num k ⬝ num n ⬝ a ⬝ b ⬝ z ⬝ ident

def box (d : T) (n : Nat) (f : Data) :=
  frame (d ⬝ d) 0 n ident ident (vec n f)

def state (d : T) (n : Nat) (a b : T) (f : Data) :=
  frame (d ⬝ d) 1 n a b (vec n f)

def entry (a b : T) (n : Nat) (g : Bits) := (if g n then b else a) ⬝ num n

def branch (d : T) (n : Nat) (z : T) := box d n fun g =>
  box d (n+1) fun h => read (n+1) (add (add h g) (bit n)) z

def grow (d : T) (n : Nat) (a b z : T) := box d n fun g =>
  state d (n+1) a b fun h => tuple (read n (add h g) z) (entry a b n h)

abbrev Args := ((((T × Nat) × Nat) × T) × T) × T

def program (x : Args) :=
  let d := x.1.1.1.1.1
  let k := x.1.1.1.1.2
  let n := x.1.1.1.2
  let a := x.1.1.2
  let b := x.1.2
  let z := x.2
  if k = 0 then Program.choose n (tag 0 ⬝ z) (fun m => branch d m z)
  else grow d n a b z

variable {α : Type} [Model α] {d a b z : α → T} {n : α → Nat} {f : α → Data}

theorem frameMap (k) (pc : Maps d) (pn : Maps n) (pa : Maps a) (pb : Maps b) (pz : Maps z) :
    Maps (fun x => frame (d x ⬝ d x) k (n x) (a x) (b x) (z x)) :=
  applyRaw (applyRaw (applyRaw (applyRaw (applyRaw (applyRaw (applyRaw pc pc)
    (literal (numClosed k)).const) (digitRaw pn)) pa) pb) pz) (literal (t:=ident) (by simp [Closed,ident])).const

theorem boxMap (pc : Maps d) (pn : Maps n) (pf : Maps f) :
    Maps (fun x => box (d x) (n x) (f x)) :=
  frameMap 0 pc pn (literal (t:=ident) (by simp [Closed,ident])).const
    (literal (t:=ident) (by simp [Closed,ident])).const ((vecMap.comp pn).use pf)

theorem stateMap (pc : Maps d) (pn : Maps n) (pa : Maps a) (pb : Maps b) (pf : Maps f) :
    Maps (fun x => state (d x) (n x) (a x) (b x) (f x)) :=
  frameMap 1 pc pn pa pb ((vecMap.comp pn).use pf)

theorem branchMap (pc : Maps d) (pn : Maps n) (pz : Maps z) :
    Maps (fun x => branch (d x) (n x) (z x)) := by
  apply boxMap pc pn
  apply Maps.lam
  apply boxMap (pc.comp arg.left) (pn.comp arg.left).succ
  apply Maps.lam
  have m := pn.comp (arg (α:=(α × Bits) × Bits)).left.left
  exact ((readMap.comp m.succ).use (addMap (addMap arg.right arg.left.right)
    (bitMap.comp m))).use (pz.comp arg.left.left)

theorem growMap (pc : Maps d) (pn : Maps n) (pa : Maps a) (pb : Maps b) (pz : Maps z) :
    Maps (fun x => grow (d x) (n x) (a x) (b x) (z x)) := by
  apply boxMap pc pn
  apply Maps.lam
  apply stateMap (pc.comp arg.left) (pn.comp arg.left).succ (pa.comp arg.left) (pb.comp arg.left)
  apply Maps.lam
  have m := pn.comp (arg (α:=(α × Bits) × Bits)).left.left
  apply packRaw (((readMap.comp m).use (addMap arg.right arg.left.right)).use (pz.comp arg.left.left))
  exact applyRaw (whenBit (arg.right.use m) (pb.comp arg.left.left) (pa.comp arg.left.left))
    (digitRaw m)

theorem programMap : Maps program := by
  unfold program
  dsimp
  apply Maps.cond arg.left.left.left.left.right
  · apply Maps.test arg.left.left.left.right (applyRaw (literal (tagClosed 0)).const arg.right)
    exact Maps.lam (branchMap arg.left.left.left.left.left.left arg.right arg.left.right)
  · exact growMap arg.left.left.left.left.left arg.left.left.left.right
      arg.left.left.right arg.left.right arg.right

end FrontierResearch.Hierarchy.Binary
