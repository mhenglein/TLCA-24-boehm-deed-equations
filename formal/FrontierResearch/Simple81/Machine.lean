import FrontierResearch.Simple81.Chronicle

/-! A step records the current unordered triple and gives each
of the three live fields one additional argument. -/
namespace FrontierResearch.Simple81.Tape
open T Rows Trace Plotkin Orbit
local infixl:72 " ⬝ " => T.ap

structure Recorder where
  write : T → T → T → T
  subst : ∀ σ a b c, sub σ (write a b c) = write (sub σ a) (sub σ b) (sub σ c)
  congr : ∀ {a b c x y z}, a ≈β x → b ≈β y → c ≈β z → write a b c ≈β write x y z
  cycle : ∀ a b c, write a b c ≈β write b c a
  flip : ∀ a b c, write a b c ≈β write c b a

def plain : Recorder := ⟨bag,subBag,bagCongr,cycle,Orbit.reverse⟩

variable (L : Recorder)

def state (a b c h) := pair (triple a b c) h
def tick (a b c h) := state (a ⬝ edge) (b ⬝ edge) (c ⬝ edge) (pair (L.write a b c) h)
def get (t) (i : Nat) := t ⬝ konst ⬝ port i
def machine := lam (tick L (get (v 0) 2) (get (v 0) 1) (get (v 0) 0) (v 0 ⬝ second))
def run (a b c h) := seek (machine L) (state a b c h)

theorem subState (σ a b c h) : sub σ (state a b c h) =
    state (sub σ a) (sub σ b) (sub σ c) (sub σ h) := by
  rw [state,subPair,subTriple]; rfl

theorem subTick (σ a b c h) : sub σ (tick L a b c h) =
    tick L (sub σ a) (sub σ b) (sub σ c) (sub σ h) := by
  simp only [tick,subState,sub,subPair,L.subst,fixed closedEdge]

theorem closedMachine : Closed (machine L) :=
  Shift.shutOfFixed (by intro σ; rw [machine,sub,subTick]; rfl)

theorem subRun (σ a b c h) : sub σ (run L a b c h) =
    run L (sub σ a) (sub σ b) (sub σ c) (sub σ h) := by
  rw [run,subSeek,fixed (closedMachine L),subState]; rfl

variable {x y z h a b c t : T}

theorem stateCongr (u : x ≈β a) (v : y ≈β b) (w : z ≈β c) (l : h ≈β t) :
    state x y z h ≈β state a b c t := pairCongr (tripleCongr u v w) l

theorem runCongr (u : x ≈β a) (v : y ≈β b) (w : z ≈β c) (l : h ≈β t) :
    run L x y z h ≈β run L a b c t := Orbit.congr (.refl _) (stateCongr u v w l)

theorem tickCongr (u : x ≈β a) (v : y ≈β b) (w : z ≈β c) (l : h ≈β t) :
    tick L x y z h ≈β tick L a b c t :=
  stateCongr (u.app (.refl _)) (v.app (.refl _)) (w.app (.refl _))
    (pairCongr (L.congr u v w) l)

theorem machineStep (x y z h) : machine L ⬝ state x y z h ≈β tick L x y z h := by
  have getAt (i : Nat) (g : i < 3) :
      get (state x y z h) i ≈β push z (push y (one x)) i :=
    ((firstOf ..).app (.refl _)).trans (ports _ _ _ g)
  apply Conv.trans (beta ..)
  rw [subTick]
  exact tickCongr L (getAt 2 (by decide)) (getAt 1 (by decide))
    (getAt 0 (by decide)) (secondOf ..)

theorem firstStep (x y z h) : run L x y z h ≈β
    run L (x ⬝ edge) (y ⬝ edge) (z ⬝ edge) (pair (L.write x y z) h) :=
  (Orbit.advance ..).trans (Orbit.congr (.refl _) (machineStep ..))

def field (x : T) : Nat → T
  | 0 => x
  | n+1 => field x n ⬝ edge

def history (x y z h : T) : Nat → T
  | 0 => h
  | n+1 => pair (L.write (field x n) (field y n) (field z n)) (history x y z h n)

theorem after (x y z h n) :
    Hierarchy.Rotation.iter (machine L) (state x y z h) n ≈β
      state (field x n) (field y n) (field z n) (history L x y z h n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact ((Conv.refl _).app ih).trans (machineStep ..)

/-- Equality gives a match of nonempty prefixes, including the
current cell even when one of the two step counts is zero. -/
theorem histories {L : Recorder} (e : run L x y z h ≈β run L a b c t) :
    ∃ m n, history L x y z h (m+1) ≈β history L a b c t (n+1) := by
  obtain ⟨m,n,j⟩ := (kernel ..).mp e
  obtain ⟨k,l⟩ := pairInj ((after ..).symm.trans (j.trans (after ..)))
  obtain ⟨f,g,i⟩ := tripleInj k
  exact ⟨m,n,pairCongr (L.congr f g i) l⟩

end FrontierResearch.Simple81.Tape
