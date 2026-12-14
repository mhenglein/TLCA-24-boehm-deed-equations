import FrontierResearch.Hierarchy.PointEmitCube

/-! Separate existence of a compiled controller from the algebra of
its actions. All variables in the body except the gate are bound. -/
namespace FrontierResearch.Hierarchy.Binary
open T Budget Program Realizers Rows Trace
local infixl:72 " ⬝ " => T.ap
attribute [local instance] material truth

def args (d k n a b z : T) := tuple (tuple (tuple (tuple (tuple d k) n) a) b) z

structure Controller where
  code : T
  shut : Closed code
  works : ∀ d k n a b z,
    Path 0 (invoke code (args d (num k) (num n) a b z)) (program (((((d,k),n),a),b),z))

theorem supplied : Nonempty Controller := by
  obtain ⟨p,c,h⟩ := programMap.given
  refine ⟨p,c,fun d k n a b z => h (((((d,k),n),a),b),z) _ ?_⟩
  exact together (together (together (together (together Path.nil Path.nil) Path.nil)
    Path.nil) Path.nil) Path.nil

variable (c : Controller)

def source := wrap 6 (v 0 ⬝ invoke c.code (args (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)))
def key := Budget.gate (source c)
def live := frame (result (source c))
def Q := box (key c)
def Y := state (key c)

theorem dispatch (k n a b z) :
    Path 0 (live c k n a b z) (program (((((key c,k),n),a),b),z)) := by
  have g := deliver 5 (invoke c.code (args (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)))
    (fun _ => key c) (push ident (push z (push b (push a (push (num n) (one (num k)))))))
  rw [sub,subInvoke,fixed c.shut] at g
  simp only [args,subTuple,sub] at g
  exact joinFree g (joinFree (Budget.identity _) (c.works ..))

def transpose (f : Data) (g : Bits) : Data := fun h => f (add h g)

def expand : Nat → Data → T
  | 0, f => tag 0 ⬝ f zero
  | n+1, f => Q c n fun g => Q c (n+1) (transpose f (add g (bit n)))

def extend (n : Nat) (a b : T) (f : Data) (g : Bits) : Data :=
  fun h => tuple (f (add (clip n h) g)) (entry a b n h)

def advance (n : Nat) (a b : T) (f : Data) :=
  Q c n fun g => Y c (n+1) a b (extend n a b f g)

theorem boxPath {n f h} (p : ∀ g, Below n g → Path 0 (f g) (h g)) :
    Path 0 (Q c n f) (Q c n h) := ((vecPath p).arg _).app _

theorem statePath {n f h} (a b) (p : ∀ g, Below n g → Path 0 (f g) (h g)) :
    Path 0 (Y c n a b f) (Y c n a b h) := ((vecPath p).arg _).app _

theorem openBox (n f) : Path 0 (live c 0 n ident ident (vec n f)) (expand c n f) := by
  apply joinFree (dispatch ..)
  cases n with
  | zero => exact .nil
  | succ n =>
    apply boxPath
    intro g u
    apply boxPath
    intro h v
    have k := readVec (n+1) (add (add h g) (bit n)) f
    rw [add_assoc,(v.added u.flip).clipped] at k
    unfold transpose
    rw [add_assoc]
    exact k

theorem openState (n a b f) : Path 0 (live c 1 n a b (vec n f)) (advance c n a b f) := by
  apply joinFree (dispatch ..)
  apply boxPath
  intro g u
  apply statePath
  intro h _
  apply tuplePath _ .nil
  have k := readVec n (add h g) f
  rw [clippedAdd,u.clipped] at k
  exact k

theorem unfoldQ (n f) : Q c n f ≈β expand c n f :=
  (((((((release (source c)).app _).app _).app _).app _).app _).app _).conv.trans
    (openBox ..).conv

theorem unfoldY (n a b f) : Y c n a b f ≈β advance c n a b f :=
  (((((((release (source c)).app _).app _).app _).app _).app _).app _).conv.trans
    (openState ..).conv

end FrontierResearch.Hierarchy.Binary
