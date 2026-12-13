import FrontierResearch.Decoder

namespace FrontierResearch
open T

/-- E is the inverse image of the fully applied relation along the tuple of
probe readings. Every closed tuple is in the image of that map. -/
def EncodedInclusion (c : Env) (p q u w : T) : Prop :=
  ∀ s, Closed s → Solves (normalized c p) (normalized c q) s →
    Solves (normalized c u) (normalized c w) s

def TupleInclusion (m : Nat) (p q u w : T) : Prop :=
  ∀ a : Env, (∀ i, i < m → Closed (a i)) →
    sub a p ≈β sub a q → sub a u ≈β sub a w

theorem relation {m c p q u w} (hc : Markers m c)
    (hp : Input m p) (hq : Input m q) (hu : Input m u) (hw : Input m w) :
    EncodedInclusion c p q u w ↔ TupleInclusion m p q u w := by
  constructor
  · intro incl a ha
    obtain ⟨d,hd,reads⟩ := Observe.decoder hc
    have slot := viaReads reads a
    have cl := viaScope hd (tableScope ha)
    have view {t z} (ht : Input m t) (hz : Input m z) :
        Solves (normalized c t) (normalized c z) (via d (table m a)) ↔
          sub a t ≈β sub a z :=
      (changeSides ((normalize ht hc).1.app (.refl _))
        ((normalize hz hc).1.app (.refl _))).symm.trans (Rows.encoded ht hz slot)
    exact fun e => (view hu hw).mp (incl _ cl ((view hp hq).mpr e))
  · intro tuple s hs e
    apply (Universal.deedRow hu hw hc).mpr
    exact tuple (fun i => ap s (c i)) (fun i hi => ⟨hs,hc.closed i hi⟩)
      ((Universal.deedRow hp hq hc).mp e)

end FrontierResearch
