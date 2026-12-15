import FrontierResearch.Simple81.Chronicle

/-! A step records the current unordered triple and gives each
of the three live fields one additional argument. -/
namespace FrontierResearch.Simple81.Tape
open T Rows Trace Plotkin Orbit
local infixl:72 " ⬝ " => T.ap

def state (a b c h) := pair (triple a b c) h
def tick (a b c h) := state (a ⬝ edge) (b ⬝ edge) (c ⬝ edge) (pair (bag a b c) h)
def get (t) (i : Nat) := t ⬝ konst ⬝ port i
def machine := lam (tick (get (v 0) 2) (get (v 0) 1) (get (v 0) 0) (v 0 ⬝ second))
def run (a b c h) := seek machine (state a b c h)

theorem subState (σ a b c h) : sub σ (state a b c h) =
    state (sub σ a) (sub σ b) (sub σ c) (sub σ h) := by
  rw [state,subPair,subTriple]; rfl

theorem subTick (σ a b c h) : sub σ (tick a b c h) =
    tick (sub σ a) (sub σ b) (sub σ c) (sub σ h) := by
  simp only [tick,subState,sub,subPair,subBag,fixed closedEdge]

theorem closedMachine : Closed machine :=
  Shift.shutOfFixed (by intro σ; rw [machine,sub,subTick]; rfl)

theorem subRun (σ a b c h) : sub σ (run a b c h) =
    run (sub σ a) (sub σ b) (sub σ c) (sub σ h) := by
  rw [run,subSeek,fixed closedMachine,subState]; rfl

variable {x y z h a b c t : T}

theorem stateCongr (u : x ≈β a) (v : y ≈β b) (w : z ≈β c) (l : h ≈β t) :
    state x y z h ≈β state a b c t := pairCongr (tripleCongr u v w) l

theorem runCongr (u : x ≈β a) (v : y ≈β b) (w : z ≈β c) (l : h ≈β t) :
    run x y z h ≈β run a b c t := Orbit.congr (.refl _) (stateCongr u v w l)

theorem tickCongr (u : x ≈β a) (v : y ≈β b) (w : z ≈β c) (l : h ≈β t) :
    tick x y z h ≈β tick a b c t :=
  stateCongr (u.app (.refl _)) (v.app (.refl _)) (w.app (.refl _))
    (pairCongr (bagCongr u v w) l)

theorem machineStep (x y z h) : machine ⬝ state x y z h ≈β tick x y z h := by
  have getAt (i : Nat) (g : i < 3) :
      get (state x y z h) i ≈β push z (push y (one x)) i :=
    ((firstOf ..).app (.refl _)).trans (ports _ _ _ g)
  apply Conv.trans (beta ..)
  rw [subTick]
  exact tickCongr (getAt 2 (by decide)) (getAt 1 (by decide))
    (getAt 0 (by decide)) (secondOf ..)

theorem firstStep (x y z h) : run x y z h ≈β
    run (x ⬝ edge) (y ⬝ edge) (z ⬝ edge) (pair (bag x y z) h) :=
  (Orbit.advance ..).trans (Orbit.congr (.refl _) (machineStep ..))

def field (x : T) : Nat → T
  | 0 => x
  | n+1 => field x n ⬝ edge

def history (x y z h : T) : Nat → T
  | 0 => h
  | n+1 => pair (bag (field x n) (field y n) (field z n)) (history x y z h n)

theorem after (x y z h n) :
    Hierarchy.Rotation.iter machine (state x y z h) n ≈β
      state (field x n) (field y n) (field z n) (history x y z h n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact ((Conv.refl _).app ih).trans (machineStep ..)

/-- Equality gives a match of nonempty prefixes, including the
current cell even when one of the two step counts is zero. -/
theorem histories (e : run x y z h ≈β run a b c t) :
    ∃ m n, history x y z h (m+1) ≈β history a b c t (n+1) := by
  obtain ⟨m,n,j⟩ := (kernel ..).mp e
  obtain ⟨k,l⟩ := pairInj ((after ..).symm.trans (j.trans (after ..)))
  obtain ⟨f,g,i⟩ := tripleInj k
  exact ⟨m,n,pairCongr (bagCongr f g i) l⟩

end FrontierResearch.Simple81.Tape
