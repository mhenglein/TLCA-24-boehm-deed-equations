import FrontierResearch.Hierarchy.PointCut

/-! Two commands with a shared recursive reference. A transition
at the front adds a block of ordinary arguments. The rear
transition extends only the tape. -/
namespace FrontierResearch.Hierarchy.Slide
open T Trace Budget
open OpenLaw (Op)
local infixl:72 " ⬝ " => T.ap

structure Code where
  left : Op
  right : Op
  args : List Op

def block (a : Code) (h : T) := a.args.map (fun o => o h ident)
def slot (u z) := tag 0 ⬝ u ⬝ z
def cmd (h : T) (i : Nat) (u z : T) := h ⬝ h ⬝ markers 4 i ⬝ u ⬝ z ⬝ ident
def raw (h u) := cmd h 1 u (cmd h 2 u ident)

def move (a : Code) (h b u z) :=
  Program.pick b ident
    (slot (a.right h u) (cmd h 2 (a.right h u) ident))
    (run (cmd h 1 (a.left h u) (slot u z)) (block a h))

def source (a) := wrap 4 (v 0 ⬝ move a (v 4) (v 3) (v 2) (v 1))
def key (a) := Budget.gate (source a)
def front (a) := cmd (key a) 1
def rear (a u) := cmd (key a) 2 u ident
def startAt (a) := raw (key a)

variable {a : Code} {p q u z : T}

theorem subCmd (σ h i u z) (j : i < 4) :
    sub σ (cmd h i u z) = cmd (sub σ h) i (sub σ u) (sub σ z) := by
  simp only [cmd,sub,fixed (selectorClosed j)]
  rfl

theorem subRaw (σ h u) : sub σ (raw h u) = raw (sub σ h) (sub σ u) := by
  simp only [raw,subCmd _ _ 1 _ _ (by decide),subCmd _ _ 2 _ _ (by decide)]
  rfl

theorem subFront (σ a u z) :
    sub σ (front a u z) = front a (sub σ u) (sub σ z) := by
  rw [front,subCmd _ _ _ _ _ (by decide),key,fixed (gateData _).1]

theorem subRear (σ a u) : sub σ (rear a u) = rear a (sub σ u) := by
  rw [rear,subCmd _ _ _ _ _ (by decide),key,fixed (gateData _).1]
  rfl

theorem subSlot (σ u z) : sub σ (slot u z) = slot (sub σ u) (sub σ z) := rfl

theorem subBlock (σ a h) : (block a h).map (sub σ) = block a (sub σ h) := by
  simp only [block,List.map_map,Function.comp_def,Op.subst]
  rfl

theorem subMove (σ a h b u z) :
    sub σ (move a h b u z) = move a (sub σ h) (sub σ b) (sub σ u) (sub σ z) := by
  simp only [move,Program.pick,sub,subSlot,Op.subst,subCmd _ _ 1 _ _ (by decide),
    subCmd _ _ 2 _ _ (by decide),runSub,subBlock]
  rfl

def sent (a : Code) (i : Nat) (u z) := result (source a) ⬝ markers 4 i ⬝ u ⬝ z ⬝ ident

theorem openCmd (a i u z) :
    Path 0 (sent a i u z) (move a (key a) (markers 4 i) u z) := by
  let σ := push ident (push z (push u (one (markers 4 i))))
  have j := deliver 3 (move a (v 4) (v 3) (v 2) (v 1)) (Program.selfEnv (source a)) σ
  rw [sub,subMove] at j
  exact joinFree j (Budget.identity _)

theorem openFront (a u z) :
    Path 0 (sent a 1 u z)
      (run (front a (a.left (key a) u) (slot u z)) (block a (key a))) :=
  joinFree (openCmd ..) (Program.select 1 _ _ _ (by decide))

theorem openRear (a u) :
    Path 0 (sent a 2 u ident)
      (slot (a.right (key a) u) (rear a (a.right (key a) u))) :=
  joinFree (openCmd ..) (Program.select 2 _ _ _ (by decide))

theorem releaseCmd (a i u z) : cmd (key a) i u z ≈β sent a i u z :=
  (((((release (source a)).app _).app _).app _).app _).conv

theorem expandFront (a u z) : front a u z ≈β
    run (front a (a.left (key a) u) (slot u z)) (block a (key a)) :=
  (releaseCmd ..).trans (openFront ..).conv

theorem expandRear (a u) :
    rear a u ≈β slot (a.right (key a) u) (rear a (a.right (key a) u)) :=
  (releaseCmd ..).trans (openRear ..).conv

theorem identify (h : a.left (key a) p ≈β q) (j : a.right (key a) q ≈β p) :
    startAt a p ≈β run (startAt a q) (block a (key a)) := by
  apply (expandFront a p (rear a p)).trans
  apply runCongr _ (.refl _)
  have y : rear a q ≈β slot p (rear a p) := (expandRear a q).trans
    (((Conv.refl _).app j).app ((((Conv.refl _).app j).app (.refl _)).app (.refl _)))
  exact (((Conv.refl _).app h).app y.symm).app (.refl _)

end FrontierResearch.Hierarchy.Slide
