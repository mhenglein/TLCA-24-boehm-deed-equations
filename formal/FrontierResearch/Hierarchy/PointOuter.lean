import FrontierResearch.Hierarchy.PointNesting

/-! Recover first an independent outer value or an equality at
the inner call. The other field then gives an independent inner
value. All uses of the marker in X are excluded by closedness. -/
namespace FrontierResearch.Hierarchy.Nested
open T Rows Trace Plotkin Layer Contexts
local infixl:72 " ⬝ " => T.ap

def probeV := eta (v 1)
def selfV := v 1 ⬝ probeV
def shifted (t p x) := display t p x probeV selfV (v 2) (v 0)

def OuterFree (t u x) :=
  eval t x (eta (v 0)) (v 2) ≈β eval u x (eta (v 0)) (v 2)
def InnerFree (p x) :=
  applyP p x (eta (v 0)) probeV (v 0 ⬝ probeV) ≈β applyP p x (eta (v 0)) probeV (v 2)

variable {t u p x : T} {d : Test}

theorem readTap (e : d.atArg = if d.last then probeV else ident) :
    Read d 0 (tap (v 0) probeV) (eta (v 0)) := by
  apply Read.abs
  apply Read.regular (.name (by decide))
  rw [e,overOne]
  cases d.last <;> exact .refl _

theorem readV : Read d 0 probeV probeV :=
  Read.abs (.app (Read.param (i:=0)) (.name (by decide)))

def outerTest (p x) (bad : ¬ right p x (v 0) probeV selfV (v 2) ≈β
    middle p x (v 0) probeV ⬝ probeV) : Test where
  last := true
  atArg := probeV
  arg := middle p x (v 0) probeV
  exception := right p x (v 0) probeV selfV (v 2)
  apart := bad

theorem readOuter (cx : Closed x) (h : Scope 3 t)
    (bad : ¬ right p x (v 0) probeV selfV (v 2) ≈β middle p x (v 0) probeV ⬝ probeV) :
    Read (outerTest p x bad) 0 (shifted t p x) (eval t x (eta (v 0)) (v 2)) := by
  apply Read.inside h
  apply three
  · apply Read.exceptional
    · rw [overZero]; exact .refl _
    · rw [overZero]; exact .refl _
  · exact readTap rfl
  · exact .plain cx

def innerTest : Test where
  last := false
  atArg := ident
  arg := probeV
  exception := v 2
  apart := by
    intro h
    have e := h.trans (etaAt _ _)
    have a : Normal (v 1 ⬝ ident) := by simp [Head,ident]
    cases uniqueNF (show Normal (v 2) from trivial) a e

theorem readAt (cx : Closed x) (g : Scope 4 p) (j w)
    (a : Read innerTest 0 (v 0 ⬝ probeV ⬝ j ⬝ selfV) w) :
    Read innerTest 0 (right p x (v 0) probeV selfV j)
      (applyP p x (eta (v 0)) probeV w) := by
  apply Read.inside g
  exact four a readV (readTap rfl) (Read.plain cx)

theorem freeOfInner (cx : Closed x) (g : Scope 4 p)
    (h : right p x (v 0) probeV selfV (v 2) ≈β middle p x (v 0) probeV ⬝ probeV) :
    InnerFree p x := by
  have j := (h.trans (atV g ..)).symm
  apply (readAt cx g _ _ ?_).reflect (readAt cx g _ _ ?_) j
  · apply Read.regular readV
    rw [overZero]
    exact (etaAt ..).symm
  · apply Read.exceptional <;> rw [overZero] <;> exact .refl _

theorem dichotomy (cx : Closed x) (g : Scope 4 p) (h : Scope 3 t) (i : Scope 3 u)
    (e : shifted t p x ≈β shifted u p x) : OuterFree t u x ∨ InnerFree p x := by
  by_cases q : right p x (v 0) probeV selfV (v 2) ≈β middle p x (v 0) probeV ⬝ probeV
  · exact .inr (freeOfInner cx g q)
  · exact .inl ((readOuter cx h q).reflect (readOuter cx i q) e)

end FrontierResearch.Hierarchy.Nested
