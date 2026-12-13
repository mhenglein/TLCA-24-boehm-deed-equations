import FrontierResearch.ProbeStates
import FrontierResearch.ProbeRelabel

/-! Characterize observations at an arbitrary candidate. The family may
be empty or infinite. The list corollary uses the existing definition. -/
namespace FrontierResearch.Probe
open T Diagram
variable {ι : Type}

def Family (good : T → Prop) (m : Nat) (c : Env) (x : T) (s : ι → T) :=
  ∀ p q u w, good p → good q → good u → good w →
    (∀ i, Solves (normalized c p) (normalized c q) (s i) ↔
      Solves (normalized c u) (normalized c w) (s i)) →
    (Solves (wrap m p) (wrap m q) x ↔ Solves (wrap m u) (wrap m w) x)

def labels (m : Nat) (r : Env) (d : ι → Env) (a : Tag → Prop)
    (k : Nat) (z : ι → Nat) :=
  ∃ t w, Seen m r d a t w ∧ name t = k ∧ (fun i => name (w i)) = z

theorem labelsIff {m r d a good k z} (ok : Filter m a good) :
    labels (ι:=ι) m r d a k z ↔
      ∃ p, good p ∧ name (sub r p) = k ∧ (fun i => name (sub (d i) p)) = z := by
  constructor
  · rintro ⟨t,w,h,rfl,rfl⟩
    obtain ⟨p,g,rfl,rfl⟩ := (seenIff ok).mp h
    exact ⟨p,g,rfl,rfl⟩
  · rintro ⟨p,g,rfl,rfl⟩
    exact ⟨_,_,(seenIff ok).mpr ⟨p,g,rfl,rfl⟩,rfl,rfl⟩

/-- Only the readings enter the right hand side. -/
theorem familyCriterion {n c good a x} {s : ι → T}
    (hc : Markers (n+1) c) (ok : Filter (n+1) a good) :
    Family good (n+1) c x s ↔
      Covariant (labels (n+1) (row n x) (fun i => readings (s i) c) a) := by
  rw [← covarianceIff]
  have orig (p q) : Solves (wrap (n+1) p) (wrap (n+1) q) x ↔
      name (sub (row n x) p) = name (sub (row n x) q) := originalRow.trans names.symm
  have obs {p q} (u : good p) (v : good q) (i : ι) :
      Solves (normalized c p) (normalized c q) (s i) ↔
        name (sub (readings (s i) c) p) = name (sub (readings (s i) c) q) :=
    (answer hc ((ok p).mp u).1.1 ((ok q).mp v).1.1 (s i)).trans names.symm
  constructor
  · intro h _ _ _ _ _ _ _ _ f g j k bits
    obtain ⟨p,p₁,rfl,rfl⟩ := (labelsIff ok).mp f
    obtain ⟨q,q₁,rfl,rfl⟩ := (labelsIff ok).mp g
    obtain ⟨u,u₁,rfl,rfl⟩ := (labelsIff ok).mp j
    obtain ⟨w,w₁,rfl,rfl⟩ := (labelsIff ok).mp k
    rw [← orig,← orig]
    exact h p q u w p₁ q₁ u₁ w₁ fun i =>
      (obs p₁ q₁ i).trans ((bits i).trans (obs u₁ w₁ i).symm)
  · intro h p q u w p₁ q₁ u₁ w₁ bits
    rw [orig,orig]
    exact h ((labelsIff ok).mpr ⟨p,p₁,rfl,rfl⟩) ((labelsIff ok).mpr ⟨q,q₁,rfl,rfl⟩)
      ((labelsIff ok).mpr ⟨u,u₁,rfl,rfl⟩) ((labelsIff ok).mpr ⟨w,w₁,rfl,rfl⟩)
      fun i => (obs p₁ q₁ i).symm.trans ((bits i).trans (obs u₁ w₁ i))

theorem listCriterion {n c good a x ss}
    (hc : Markers (n+1) c) (ok : Filter (n+1) a good) :
    Sufficient good (n+1) c x ss ↔
      Covariant (labels (n+1) (row n x) (fun i : {s // s ∈ ss} => readings i.val c) a) := by
  rw [← familyCriterion (s:=fun i : {s // s ∈ ss} => i.val) hc ok]
  exact ⟨fun h p q u w f g j k bits => h p q u w f g j k (fun s e => bits ⟨s,e⟩),
    fun h p q u w f g j k bits => h p q u w f g j k fun i => bits i.val i.property⟩

/-- In the singleton case one can use two maps on syntax directly. -/
def column (m : Nat) (r d : Env) (a : Tag → Prop) (x y : T) :=
  Seen m r (fun _ : Unit => d) a x (fun _ => y)

theorem columnIff {m r d a good x y} (ok : Filter m a good) :
    column m r d a x y ↔ ∃ p, good p ∧ sub r p = x ∧ sub d p = y := by
  rw [column,seenIff ok]
  constructor
  · rintro ⟨p,h,rfl,e⟩
    exact ⟨p,h,rfl,congrFun e ()⟩
  · rintro ⟨p,h,rfl,rfl⟩
    exact ⟨p,h,rfl,rfl⟩

theorem columnSplit {m r d a good} (ok : Filter m a good) :
    Matches good r d ↔ Split (column m r d a) := by
  rw [splitIff]
  constructor
  · intro h x y z u e f
    obtain ⟨p,hp,rfl,rfl⟩ := (columnIff ok).mp e
    obtain ⟨q,hq,rfl,rfl⟩ := (columnIff ok).mp f
    exact h p q hp hq
  · exact fun h p q hp hq => h _ _ _ _
      ((columnIff ok).mpr ⟨p,hp,rfl,rfl⟩) ((columnIff ok).mpr ⟨q,hq,rfl,rfl⟩)

theorem singleWhole {n c x s} (hc : Markers (n+2) c) :
    Sufficient (CleanInput (n+2)) (n+2) c x [s] ↔
      Split (column (n+2) (row (n+1) x) (readings s c) Tag.safe) :=
  (wholeIff hc).trans (columnSplit (safeBodies _))

theorem singleBody {n c x s} (hc : Markers (n+2) c) :
    Sufficient (CleanBody (n+2)) (n+2) c x [s] ↔
      Split (column (n+2) (row (n+1) x) (readings s c) (fun _ => True)) :=
  (bodyIff hc).trans (columnSplit (allBodies _))

/-- Constant truth is the extra possibility, in particular at arity
one. At higher arities the last variable and its self-application
exclude this case. -/
def Constant (R : T → T → Prop) := ∃ t, ∀ x y, R x y → x ≈β t

theorem singleCriterion {n c x s a good} (hc : Markers (n+1) c)
    (ok : Filter (n+1) a good) :
    Sufficient good (n+1) c x [s] ↔
      Constant (column (n+1) (row n x) (readings s c) a) ∨
      Split (column (n+1) (row n x) (readings s c) a) := by
  rw [← columnSplit ok]
  by_cases fail : ∃ p q, good p ∧ good q ∧ ¬ Solves (wrap (n+1) p) (wrap (n+1) q) x
  · rw [singletonIff hc (fun p h => ((ok p).mp h).1.1) fail]
    refine ⟨Or.inr,fun h => h.elim ?_ id⟩
    rintro ⟨t,g⟩
    obtain ⟨p,q,hp,hq,bad⟩ := fail
    have e := g _ _ ((columnIff ok).mpr ⟨p,hp,rfl,rfl⟩)
    have f := g _ _ ((columnIff ok).mpr ⟨q,hq,rfl,rfl⟩)
    exact (bad (originalRow.mpr (e.trans f.symm))).elim
  · have all {p q} (hp : good p) (hq : good q) :
        Solves (wrap (n+1) p) (wrap (n+1) q) x :=
      Classical.byContradiction fun bad => fail ⟨p,q,hp,hq,bad⟩
    refine ⟨fun _ => Or.inl ?_,fun _ _ _ _ _ f g j k _ => iff_of_true (all f g) (all j k)⟩
    by_cases ex : ∃ p, good p
    · obtain ⟨p,hp⟩ := ex
      refine ⟨sub (row n x) p,fun u v hv => ?_⟩
      obtain ⟨q,hq,rfl,rfl⟩ := (columnIff ok).mp hv
      exact originalRow.mp (all hq hp)
    · refine ⟨ident,fun u v hv => ?_⟩
      obtain ⟨q,hq,_⟩ := (columnIff ok).mp hv
      exact (ex ⟨q,hq⟩).elim

/-- The empty family works exactly at constant truth on these domains. -/
theorem emptyCriterion {m c good x} :
    Sufficient good m c x [] ↔
      ∀ p q, good p → good q → Solves (wrap m p) (wrap m q) x := by
  exact ⟨fun h p q a b => (h p p p q a a a b (by simp)).mp (.refl _),
    fun h p q u w a b d e _ => iff_of_true (h p q a b) (h u w d e)⟩

end FrontierResearch.Probe
