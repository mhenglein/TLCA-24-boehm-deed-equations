import FrontierResearch.Normal
import FrontierResearch.Decoder

/-!
Known-arity decoding for the deed encoding.

The decoder is deliberately allowed to be open in the outer `m` binders.  It
uses a closed term which maps the supplied markers to the corresponding
projections.  Applying an encoded term to this probe therefore recovers the
original body under the same prefix.
-/
namespace FrontierResearch
open T
local infixl:72 " ⬝ " => T.ap

/-- Under `m` prefix binders, apply `d` to the fresh argument and then to all
the prefix variables.  `feed` visits slot `m-1` first, which agrees with the
de Bruijn convention used by `wrap`. -/
def readProbe (m : Nat) (d : T) : T :=
  lam (feed m (ap (ren Nat.succ d) (v 0)) (fun i => v (i+1)))

/-- Rebuild the original term by applying a deed to the read probe. -/
def readout (m : Nat) (d f : T) : T :=
  wrap m (f ⬝ readProbe m d)

theorem readProbeScope {m d} (hd : Closed d) : Scope m (readProbe m d) := by
  unfold readProbe
  apply scopeFeed
  · exact ⟨scopeRen hd (by intros; omega), Nat.zero_lt_succ _⟩
  · intro i hi
    exact Nat.succ_lt_succ hi

theorem readProbeReads {m c d}
    (r : Reads m c d (markers m)) :
    Reads m c (readProbe m d) (fun i => v i) := by
  intro i hi
  unfold readProbe
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [subFeed,sub,subRen,one,subId]
  have e := r i hi
  unfold markers at e
  have hfeed := feedEq (n:=m) (a:=fun j => v j) (b:=fun j => v j)
    e (fun _ _ => .refl _)
  have hfull := full m (v i) (fun j => v j)
  rw [sub,slot hi] at hfull
  exact hfeed.trans hfull

theorem wrapConv {m p q} (h : p ≈β q) : wrap m p ≈β wrap m q := by
  induction m with
  | zero => exact h
  | succ m ih => exact Conv.abs ih

theorem readoutBody {m c d p} (hp : Input m p)
    (r : Reads m c d (markers m)) :
    readout m d (code m c (wrap m p)) ≈β wrap m p := by
  unfold readout
  -- `readCode` gives the body obtained by reading each marker as its
  -- corresponding free variable.
  have h := readCode (m:=m) (c:=c) (s:=readProbe m d)
    (a:=fun i => v i) (readProbeReads r) p
  have z : ap (code m c (wrap m p)) (readProbe m d) ≈β p := by
    have hs : sub (fill m (fun i => v i) v) p = p := by
      exact (agree hp.1 (q:=v) (fun i hi => slot hi _ _)).trans (subId p)
    have hz : sub (fill m (fun i => v i) v) p ≈β p := by
      rw [hs]
      exact .refl _
    exact h.trans hz
  exact wrapConv z

/-- The known-arity readout is a left inverse of the encoding, up to beta
conversion.  No eta rule is used. -/
theorem readoutLeftInverse {m c d p} (hp : Input m p)
    (r : Reads m c d (markers m)) :
    readout m d (code m c (wrap m p)) ≈β wrap m p :=
  readoutBody hp r

/-- Equality of two encoded terms can therefore be decoded at known arity. -/
theorem readoutReflects {m c d p q} (hp : Input m p) (hq : Input m q)
    (r : Reads m c d (markers m))
    (h : code m c (wrap m p) ≈β code m c (wrap m q)) :
    wrap m p ≈β wrap m q := by
  have j : readout m d (code m c (wrap m p)) ≈β
      readout m d (code m c (wrap m q)) := by
    exact wrapConv (h.app (.refl _))
  exact (readoutLeftInverse hp r).symm.trans
    (j.trans (readoutLeftInverse hq r))

/-- The decoder existence theorem discharges the readout hypothesis for every
admissible marker family. -/
theorem readoutReflectsMarkers {m c p q} (hp : Input m p) (hq : Input m q)
    (hc : Markers m c)
    (h : code m c (wrap m p) ≈β code m c (wrap m q)) :
    wrap m p ≈β wrap m q := by
  obtain ⟨d,_,r⟩ := Observe.decoder hc
  exact readoutReflects hp hq r h

end FrontierResearch
