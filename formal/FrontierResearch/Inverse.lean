import FrontierResearch.Labels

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

/-- Under m fresh binders, the table of variables returns the requested slot. -/
def readProbe (m : Nat) (d : T) := via d (table m v)

theorem readProbeScope {m d} (hd : Closed d) : Scope m (readProbe m d) :=
  viaScope hd (tableScope (fun _ hi => hi))

/-- Shift the free variables of the code past the new prefix. This also
makes readout capture-free on wrappers which are not closed deeds. -/
def readout (m : Nat) (d f : T) : T :=
  wrap m (sub (fun i => v (i+m)) f ⬝ readProbe m d)

theorem fillAbove (n j : Nat) (a s : Env) : fill n a s (j+n) = s j := by
  induction n generalizing j s with
  | zero => rfl
  | succ n ih =>
    rw [fill,show j+(n+1) = j+1+n by omega,ih]
    rfl

theorem refill (m : Nat) : fill m v (fun i => v (i+m)) = v := by
  funext i
  by_cases low : i < m
  · exact slot low _ _
  · have h := fillAbove m (i-m) v (fun j => v (j+m))
    rwa [show i-m+m = i by omega] at h

/-- No closedness, normality or actual-length assumption on p. -/
theorem readoutLeftInverse {m c d} (hc : ∀ i, i < m → Closed (c i))
    (r : Reads m c d (markers m)) (p : T) :
    readout m d (code m c (wrap m p)) ≈β wrap m p := by
  let s : Env := fun i => v (i+m)
  have z : sub s (code m c (wrap m p)) =
      code m (fun i => sub s (c i)) (sub s (wrap m p)) := by
    simp only [code,sub,subFeed,Trace.throughWk]
    rfl
  have hr : Reads m (fun i => sub s (c i)) (readProbe m d) v := by
    intro i hi
    simp only [fixed (hc i hi)]
    exact viaReads r v i hi
  apply (wrap_iff ..).mpr
  rw [z]
  have e := (evalCode m _ (sub s (wrap m p)) (readProbe m d)).trans
    ((feedEq (.refl _) hr).trans (plug m p s v))
  rwa [show fill m v s = v from refill m,subId] at e

/-- Decoding both normalized sides independently, even at different arities. -/
theorem readoutNormalized {m c d p} (hc : Markers m c) (hp : Input m p)
    (r : Reads m c d (markers m)) :
    readout m d (normalized c p) ≈β wrap m p := by
  have e := (normalize hp hc).1.symm.inst (fun i => v (i+m))
  exact ((wrap_iff ..).mpr (e.app (.refl _))).trans (readoutLeftInverse hc.closed r p)

theorem recoverSides {m n c e p q} (hc : Markers m c) (he : Markers n e)
    (hp : Input m p) (hq : Input n q) :
    ∃ d f, Closed d ∧ Closed f ∧ ∀ x,
      Solves (readout m d (normalized c p)) (readout n f (normalized e q)) x ↔
      Solves (wrap m p) (wrap n q) x := by
  obtain ⟨d,a,r⟩ := Observe.decoder hc
  obtain ⟨f,b,t⟩ := Observe.decoder he
  exact ⟨d,f,a,b,fun x => changeSides ((readoutNormalized hc hp r).app (.refl x))
    ((readoutNormalized he hq t).app (.refl x))⟩

/-- Take the source prefix. The de Bruijn argument indices run in reverse. -/
def shortMarkers (k : Nat) (c : Env) : Env := fun i => c (i+k)

theorem normalizedPadding {k c p} :
    normalized (shortMarkers k c) p =
      normalized c (ren (fun i => i+k) p) := by
  unfold normalized shortMarkers tapped
  rw [subRen]

/-- The low slots read the probe. The others remain free under its binder. -/
def openSlots (m : Nat) (c : Env) :=
  fill m (fun i => v 0 ⬝ Trace.wk (c i)) (fun i => v (i+1))

theorem displayCode (m c p) :
    code m c (wrap m p) ≈β lam (sub (openSlots m c) p) := by
  have z : ren Nat.succ (wrap m p) = sub (fun i => v (i+1)) (wrap m p) := by
    simpa only [subId,ren] using renSub (wrap m p) Nat.succ v
  unfold code
  rw [z]
  exact (plug ..).abs

theorem reflectScope {m n t s} (hs : ∀ i, Scope n (s i) → i < m)
    (h : Scope n (sub s t)) : Scope m t := by
  induction t generalizing m n s with
  | v i => exact hs i h
  | ap _ _ f a => exact ⟨f hs h.1,a hs h.2⟩
  | lam _ ih =>
    apply ih (s:=ext s) (n:=n+1) _ h
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i =>
      apply Nat.succ_lt_succ
      apply hs
      have back : ∀ j, j < n+1 → Scope n (one ident j) := by
        intro j hj
        cases j <;> simp [one,ident] <;> omega
      rw [← Trace.dropWk ident (s i)]
      exact scopeSub hi back

/-- A wrapper on an open normal form cannot even convert to a deed. -/
theorem deedIff {m c p} (hc : Markers m c) (hp : Neutral p) :
    (∃ d, Deed d ∧ code m c (wrap m p) ≈β d) ↔ Scope m p := by
  have slotData (i) : Neutral (openSlots m c i) ∧ (Scope 1 (openSlots m c i) → i < m) := by
    by_cases hi : i < m
    · unfold openSlots
      rw [slot hi,Trace.wk,fixedRen (hc.closed i hi)]
      exact ⟨⟨by simp [Head],by simp [Head,hc.nf i hi]⟩,fun _ => hi⟩
    · unfold openSlots
      have e := fillAbove m (i-m) (fun j => v 0 ⬝ Trace.wk (c j)) (fun j => v (j+1))
      rw [show i-m+m = i by omega] at e
      rw [e]
      simp [Neutral,Head]
  constructor
  · rintro ⟨d,⟨cl,b,rfl,_,nb⟩,eq⟩
    obtain ⟨l,g⟩ := Diagram.finiteScope p
    have nf := subNormal hp.2 g (fun i _ => (slotData i).1)
    have same := uniqueNF nf nb ((wrap_iff 1 ..).mp ((displayCode m c p).symm.trans eq))
    apply reflectScope (n:=1) (fun i => (slotData i).2)
    rw [same]
    exact cl
  · intro sc
    have e := normalize (p:=p) ⟨sc,hp⟩ hc
    exact ⟨_,e.2,e.1⟩

theorem fillDrop (m k j : Nat) (a s : Env) :
    fill (m+k) a s (j+k) = fill m (shortMarkers k a) s j := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add,fillAbove]; rfl
  | succ m ih =>
    rw [Nat.succ_add,fill,ih]
    rfl

theorem paddedCode (m k c p) :
    code m (shortMarkers k c) (wrap m p) ≈β
      code (m+k) c (wrap (m+k) (ren (fun i => i+k) p)) := by
  have same : (fun i => openSlots (m+k) c (i+k)) = openSlots m (shortMarkers k c) := by
    funext i
    exact fillDrop m k i _ _
  apply (displayCode ..).trans
  apply Conv.trans _ (displayCode ..).symm
  rw [subRen,same]
  exact .refl _

/-- Exact arity ambiguity even for open beta normal forms. The equations
are compared on the encodings themselves, before any probe is applied. -/
theorem paddedCode_iff {m k c p q} (hc : Markers (m+k) c)
    (hp : Normal p) (hq : Normal q) :
    code m (shortMarkers k c) (wrap m p) ≈β
      code (m+k) c (wrap (m+k) q) ↔
      q = ren (fun i => i+k) p := by
  constructor
  · intro h
    obtain ⟨d,_,r⟩ := Observe.decoder hc
    have e := h.symm.trans (paddedCode m k c p)
    have j := e.inst (fun i => v (i+(m+k)))
    have w := j.app (.refl (readProbe (m+k) d))
    have t := (wrap_iff (m+k) ..).mpr w
    have z := (readoutLeftInverse hc.closed r q).symm.trans
      (t.trans (readoutLeftInverse hc.closed r _))
    exact uniqueNF hq (renNormal hp _) ((wrap_iff ..).mp z)
  · rintro rfl
    exact paddedCode m k c p

theorem paddedNoLow {k p i} (hi : i < k) :
    ¬ Universal.Occurs i (ren (fun j => j+k) p) := by
  intro h
  obtain ⟨j,_,e⟩ := Observe.occPre h
  omega

theorem longerFinalUnused {m k c p q} (hk : 0 < k)
    (hc : Markers (m+k) c) (hp : Normal p) (hq : Normal q)
    (h : code m (shortMarkers k c) (wrap m p) ≈β
      code (m+k) c (wrap (m+k) q)) :
    ¬ Universal.Occurs 0 q := by
  rw [paddedCode_iff hc hp hq] at h
  subst q
  exact paddedNoLow hk

end FrontierResearch
