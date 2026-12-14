import FrontierResearch.Hierarchy.PointFan
import FrontierResearch.Hierarchy.PointHeight

/-! Realize a single choice for the packed tail as a clean deed,
retaining X in the first reading. -/
namespace FrontierResearch.Hierarchy.Permanent
open T Rows Plotkin Trace Interpolate Candidate
local infixl:72 " ⬝ " => T.ap

def observed (n : Nat) (x p : T) := sub (fan n) (sub (row n x) p)
def slot (n : Nat) (x t : T) : Env := fun i => sub (put 0 t) (observed n x (v i))
def Witness (n : Nat) (c : Env) (x z : T) :=
  Information.CleanDeed z ∧ Columns.Retains n c x z

variable {n : Nat} {x p q t z u : T} {c : Env}

theorem bounded (a : Closed x) (h : Input (n+1) p) : Scope n (sub (row n x) p) := by
  apply scopeSub h.1
  intro i hi
  by_cases j : i < n
  · rw [tail j]; exact j
  have : i = n := by omega
  subst i
  rw [first a]
  exact bigger a _

theorem distinguishes (cx : Closed x) (a : Input (n+1) p) (b : Input (n+1) q)
    (d : ¬ Solves (wrap (n+1) p) (wrap (n+1) q) x) :
    ¬ observed n x p ≈β observed n x q :=
  fun e => d (Probe.originalRow.mpr (fanReflect (bounded cx a) (bounded cx b) e))

theorem slotFirst (cx : Closed x) (n t) : slot n x t n = x := by
  simp only [slot,observed,sub,first cx,fixed cx]

theorem slotTail {i} (h : i < n) (x t) : slot n x t i = t ⬝ markers n i := by
  simp only [slot,observed,sub,tail h,fan,fixed (selectorClosed h),put,if_pos]

theorem witness (hc : Markers (n+1) c) (cx : Closed x) (ct : Closed t) :
    ∃ z, Witness n c x z ∧ Reads (n+1) c z (slot n x t) := by
  have h : ∀ i, i < n+1 → Closed (slot n x t i) := by
    intro i j
    by_cases e : i < n
    · rw [slotTail e]
      exact ⟨ct,selectorClosed e⟩
    have : i = n := by omega
    subst i
    rwa [slotFirst cx]
  obtain ⟨d,cd,s⟩ := Observe.decoder hc
  let a := via d (table (n+1) (slot n x t))
  have ca : Closed a := viaScope cd (tableScope h)
  have r : Reads (n+1) c a (slot n x t) := viaReads s _
  obtain ⟨xs,g⟩ := DeedProbe.common hc.closed hc.nf
  have deed := DeedProbe.isDeed ca g.1
  have hit : Reads (n+1) c (DeedProbe.wrapProbe xs a) (slot n x t) :=
    fun i j => (DeedProbe.readingsEq g ca i j).trans (r i j)
  have atX := hit n (Nat.lt_succ_self _)
  rw [slotFirst cx] at atX
  exact ⟨_,⟨deed,deed.1.1,atX⟩,hit⟩

theorem slotValue (n x t p) : sub (slot n x t) p = sub (put 0 t) (observed n x p) := by
  unfold slot observed
  simp only [subSub,sub]

theorem answer (hc : Markers (n+1) c) (a : Input (n+1) p) (b : Input (n+1) q)
    (h : Reads (n+1) c z (slot n x t)) :
    Solves (normalized c p) (normalized c q) z ↔ Agrees 0 (observed n x p) (observed n x q) t := by
  rw [← Diagram.codes hc a b,encoded a b h,slotValue,slotValue]
  exact Iff.rfl

theorem sound (hc : Markers (n+1) c) (a : Input (n+1) p) (b : Input (n+1) q)
    (h : Reads (n+1) c z (slot n x t)) (e : Solves (wrap (n+1) p) (wrap (n+1) q) x) :
    Solves (normalized c p) (normalized c q) z :=
  (answer hc a b h).mpr (((Probe.originalRow.mp e).inst _).inst _)

theorem loss (hc : Markers (n+1) c) (cx : Closed x)
    (a : Input (n+1) p) (b : Input (n+1) q)
    (d : ¬ Solves (wrap (n+1) p) (wrap (n+1) q) x)
    (e : ∀ t, Frozen t → ∀ z, Witness n c x z → Reads (n+1) c z (slot n x t) →
      Solves (normalized c p) (normalized c q) z) :
    Ubiquitous (sub (row n x) p) ∧ Ubiquitous (sub (row n x) q) := by
  have h : ∀ t, Frozen t → Agrees 0 (observed n x p) (observed n x q) t := by
    intro t f
    obtain ⟨z,j,g⟩ := witness hc cx f.closed
    exact (answer hc a b g).mp (e t f z j g)
  obtain ⟨l,r⟩ := everyFrozen (distinguishes cx a b d) h
  exact ⟨fun t f => (fanOk n).recovers f (l t f),fun t f => (fanOk n).recovers f (r t f)⟩

end FrontierResearch.Hierarchy.Permanent
