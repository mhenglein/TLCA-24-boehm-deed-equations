import FrontierResearch.Collapse

/-! A finite list of application equations. Labels are natural numbers.
A key contains a state and an argument template with free labels. -/
namespace FrontierResearch.Graph
open T Observe

structure Edge where
  src : Nat
  arg : T
  dst : Nat
  deriving DecidableEq, Repr

def Edge.Good (e : Edge) := Normal e.arg ∧ EtaFree e.arg ∧ Shape 0 e.arg

def Edge.Holds (e : Edge) (s : Env) := ap (s e.src) (sub s e.arg) ≈β s e.dst

def Good (es : List Edge) := ∀ e ∈ es, e.Good

def Holds (es : List Edge) (s : Env) := ∀ e ∈ es, e.Holds s

def Consistent (es : List Edge) (c : Nat → Nat) :=
  ∀ e ∈ es, ∀ f ∈ es, c e.src = c f.src → ren c e.arg = ren c f.arg → c e.dst = c f.dst

def Respects (c : Nat → Nat) (s : Env) :=
  ∀ i j, c i = c j → s i ≈β s j

end FrontierResearch.Graph
