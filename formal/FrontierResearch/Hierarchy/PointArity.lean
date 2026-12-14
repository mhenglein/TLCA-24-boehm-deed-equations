import FrontierResearch.Candidates

/-! Replacing the first variable by a normal expression and packing
all the other variables in a single slot. -/
namespace FrontierResearch.Hierarchy.Arity
open T Candidate
local infixl:72 " ⬝ " => T.ap

def RowMap (m k : Nat) (a : Env) := ∀ i, i < m → Input k (a i)

variable {m k : Nat} {a c d : Env} {p q u w x y : T}

theorem RowMap.input (h : RowMap m k a) (j : Input m p) : Input k (sub a p) :=
  ⟨scopeSub j.1 (fun i b => (h i b).1),
    subHead j.2.1 j.1 (fun i b => (h i b).2),
    subNormal j.2.2 j.1 (fun i b => (h i b).2)⟩

def RowMap.pull (h : RowMap m k a) (r : Assignment k) : Assignment m :=
  ⟨fun i => sub r.val (a i),fun i b => scopeSub (h i b).1 r.property⟩

theorem RowMap.closed (h : RowMap m k a) (r : Assignment k) (p) :
    sub r.val (sub a p) = sub (h.pull r).val p := subSub ..

theorem RowMap.same (h : RowMap m k a) (e : Same m p q u w) :
    Same k (sub a p) (sub a q) (sub a u) (sub a w) := by
  intro r
  simp only [h.closed r]
  exact e (h.pull r)

/-- An equality-preserving substitution on residuals and a left inverse
up to β on the source names. -/
def Section (r t a : Env) :=
  (∃ f, ∀ i, i < m → sub t (a i) ≈β sub f (r i)) ∧
  (∃ g, ∀ i, i < m → sub g (sub t (a i)) ≈β r i)

theorem Section.reflect {r t} (h : Section (m:=m) r t a)
    (hp : Scope m p) (hq : Scope m q) :
    sub r p ≈β sub r q ↔ sub t (sub a p) ≈β sub t (sub a q) := by
  obtain ⟨⟨f,j⟩,⟨g,l⟩⟩ := h
  simp only [subSub]
  constructor
  · intro e
    apply (changeSides (subCongr hp j) (subCongr hq j)).mpr
    simpa only [subSub] using e.inst f
  · intro e
    apply (changeSides (subCongr hp l) (subCongr hq l)).mp
    simpa only [subSub] using e.inst g

theorem lift (h : RowMap (m+1) (k+1) a)
    (s : Section (m:=m+1) (row m y) (row k x) a)
    (hc : Markers (m+1) c) (hd : Markers (k+1) d)
    (j : Point Closed (k+1) d x) : Point Closed (m+1) c y := by
  intro p q u w hp hq hu hw obs
  have seen := h.same ((rows hc hp hq hu hw).mp obs)
  have hit := j _ _ _ _ (h.input hp) (h.input hq) (h.input hu) (h.input hw)
    ((rows hd (h.input hp) (h.input hq) (h.input hu) (h.input hw)).mpr seen)
  simp only [Probe.originalRow] at hit ⊢
  exact (s.reflect hp.1 hq.1).trans (hit.trans (s.reflect hu.1 hw.1).symm)

/-- The source has m tails. Slot 0 is the last parameter at the target. -/
def pack (m : Nat) (p : T) : Env :=
  fun i => if i = m then p else v 0 ⬝ markers m i

theorem packRow (m) (h : Input (k+2) p) : RowMap (m+1) (k+2) (pack m p) := by
  intro i hi
  rw [pack]
  split
  · exact h
  · have j : i < m := by omega
    exact ⟨⟨Nat.zero_lt_succ _,Plotkin.bigger (selectorClosed j) _⟩,by simp [Head],
      by simp [Head],trivial,(selectors m).nf _ j⟩

theorem packed (m) (cy : Closed y) (e : sub (row (k+1) x) p ≈β y) :
    Section (m:=m+1) (row m y) (row (k+1) x) (pack m p) := by
  have b := tail (n:=k+1) (i:=0) (by omega) x
  constructor
  · refine ⟨fun i => v 0 ⬝ markers m i,?_⟩
    intro i hi
    rw [pack]
    split
    · subst i
      rwa [first cy,fixed cy]
    · have j : i < m := by omega
      simp only [tail j,sub,b,fixed (selectorClosed j)]
      exact .refl _
  · refine ⟨fun _ => table m v,?_⟩
    intro i hi
    rw [pack]
    split
    · subst i
      rw [first cy]
      simpa only [fixed cy] using e.inst (fun _ => table m v)
    · have j : i < m := by omega
      rw [tail j,sub,sub,b,fixed (selectorClosed j),sub,sub,fixed (selectorClosed j)]
      exact dispatch m v i j

theorem descendant (hc : Markers (m+1) c) (hd : Markers (k+2) d)
    (cy : Closed y) (hp : Input (k+2) p) (e : sub (row (k+1) x) p ≈β y) :
    Point Closed (k+2) d x → Point Closed (m+1) c y :=
  lift (packRow m hp) (packed m cy e) hc hd

theorem allArities (hc : Markers (m+2) c) (hd : Markers (k+2) d) (cx : Closed x) :
    Point Closed (m+2) c x ↔ Point Closed (k+2) d x := by
  have firstName (n) : Input (n+2) (v (n+1)) := by simp [Input,Neutral,Head]
  have same (n) : sub (row (n+1) x) (v (n+1)) ≈β x := by
    rw [sub,first cx]
    exact .refl _
  exact ⟨descendant hd hc cx (firstName _) (same _),descendant hc hd cx (firstName _) (same _)⟩

/-- A closed probe on the compiled bodies is simulated by one clean
deed on the source syntax. Both sides use their own marker lists. -/
theorem simulate (h : RowMap m k a) (hc : Markers m c) (hd : Markers k d)
    {z} (hz : Closed z) :
    ∃ t, Information.CleanDeed t ∧ ∀ p, Input m p →
      normalized c p ⬝ t ≈β normalized d (sub a p) ⬝ z := by
  let r : Assignment k := ⟨fun i => z ⬝ d i,fun i hi => ⟨hz,hd.closed i hi⟩⟩
  obtain ⟨l,cl,e⟩ := Observe.decoder hc
  let b := h.pull r
  let f := via l (table m b.val)
  have cf : Closed f := viaScope cl (tableScope b.property)
  obtain ⟨xs,g⟩ := DeedProbe.common hc.closed hc.nf
  refine ⟨_,DeedProbe.isDeed cf g.1,fun p hp => ?_⟩
  apply (Information.side hc hp g cf).trans
  have left := ((normalize hp hc).1.symm.app (.refl f)).trans (readBody hp.1 (viaReads e b.val))
  have right := ((normalize (h.input hp) hd).1.symm.app (.refl z)).trans
    (readBody (a:=r.val) (h.input hp).1 (fun _ _ => .refl _))
  rw [h.closed r] at right
  exact left.trans right.symm

def One (m : Nat) (c : Env) (x : T) :=
  ∃ z, Closed z ∧ ∀ p q, Input m p → Input m q →
    (Solves (wrap m p) (wrap m q) x ↔ Solves (normalized c p) (normalized c q) z)

theorem oneDescendant (hc : Markers (m+1) c) (hd : Markers (k+2) d)
    (cy : Closed y) (hp : Input (k+2) p) (e : sub (row (k+1) x) p ≈β y)
    (j : One (k+2) d x) : One (m+1) c y := by
  obtain ⟨z,hz,g⟩ := j
  have h := packRow m hp
  obtain ⟨t,ht,sim⟩ := simulate h hc hd hz
  refine ⟨t,ht.1.1,?_⟩
  intro u w hu hw
  have law := g _ _ (h.input hu) (h.input hw)
  rw [Probe.originalRow] at law ⊢
  exact ((packed m cy e).reflect hu.1 hw.1).trans
    (law.trans (changeSides (sim _ hu) (sim _ hw)).symm)

theorem oneArities (hc : Markers (m+2) c) (hd : Markers (k+2) d) (cx : Closed x) :
    One (m+2) c x ↔ One (k+2) d x := by
  have firstName (n) : Input (n+2) (v (n+1)) := by simp [Input,Neutral,Head]
  have same (n) : sub (row (n+1) x) (v (n+1)) ≈β x := by
    rw [sub,first cx]
    exact .refl _
  exact ⟨oneDescendant hd hc cx (firstName _) (same _),
    oneDescendant hc hd cx (firstName _) (same _)⟩

end FrontierResearch.Hierarchy.Arity
