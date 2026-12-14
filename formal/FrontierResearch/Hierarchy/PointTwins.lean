import FrontierResearch.Hierarchy.PointOpposed

/-! The two probes can be chosen before either body. -/
namespace FrontierResearch.Hierarchy.Permanent
open T Rows Candidate

def Misses (n : Nat) (x t p : T) := ¬ Persistent t (sub (row n x) p)
def Answer (n : Nat) (x p q : T) := Solves (wrap (n+1) p) (wrap (n+1) q) x
def Bit (c : Env) (z p q : T) := Solves (normalized c p) (normalized c q) z

variable {n : Nat} {x p q u t z w : T} {c : Env}

theorem paired (hc : Markers (n+1) c) (cx : Closed x) (f : Frozen t) :
    ∃ z w, Witness n c x z ∧ Witness n c x w ∧
    ∀ p q, Input (n+1) p → Input (n+1) q → (Misses n x t p ∨ Misses n x t q) →
      (Answer n x p q ↔ Bit c z p q ∧ Bit c w p q) := by
  obtain ⟨z,h,g⟩ := witness hc cx f.fst.closed
  obtain ⟨w,k,l⟩ := witness hc cx f.snd.closed
  refine ⟨z,w,h,k,?_⟩
  intro p q a b e
  refine ⟨fun j => ⟨sound hc a b g j,sound hc a b l j⟩,?_⟩
  intro j
  apply Classical.byContradiction
  intro d
  obtain ⟨r,s⟩ := tests f (distinguishes cx a b d)
    ((answer hc a b g).mp j.1) ((answer hc a b l).mp j.2)
  exact e.elim (fun o => o ((fanOk n).recovers f r)) (fun o => o ((fanOk n).recovers f s))

theorem single (hc : Markers (n+1) c) (cx : Closed x) (f : Frozen t) :
    ∃ z, Witness n c x z ∧
    ∀ p q, Input (n+1) p → Input (n+1) q → Misses n x t p → Misses n x t q →
      (Answer n x p q ↔ Bit c z p q) := by
  obtain ⟨z,h,g⟩ := witness hc cx f.closed
  refine ⟨z,h,?_⟩
  intro p q a b l r
  refine ⟨sound hc a b g,?_⟩
  intro j
  apply Classical.byContradiction
  intro d
  rcases oneSide f (distinguishes cx a b d) ((answer hc a b g).mp j) with m | m
  · exact l ((fanOk n).recovers f m)
  · exact r ((fanOk n).recovers f m)

theorem obstruction (hc : Markers (n+1) c) (cx : Closed x)
    (a : Input (n+1) p) (b : Input (n+1) q) (j : Input (n+1) u) (k : Input (n+1) w)
    (s : ∀ z, Witness n c x z → Bit c z p q → Bit c z u w)
    (y : Answer n x p q) (d : ¬ Answer n x u w) :
    Ubiquitous (sub (row n x) u) ∧ Ubiquitous (sub (row n x) w) := by
  apply loss hc cx j k d
  intro _ _ z r g
  exact s z r (sound hc a b g y)

theorem retains (hc : Markers (n+1) c) (cx : Closed x)
    (s : ∀ p q, Input (n+1) p → Input (n+1) q →
      Ubiquitous (sub (row n x) p) → Ubiquitous (sub (row n x) q) → Answer n x p q) :
    Point (Witness n c x) (n+1) c x := by
  have move {p q u w} (a : Input (n+1) p) (b : Input (n+1) q)
      (j : Input (n+1) u) (k : Input (n+1) w)
      (obs : ∀ z, Witness n c x z → Bit c z p q → Bit c z u w)
      (y : Answer n x p q) : Answer n x u w := by
    apply Classical.byContradiction
    intro d
    obtain ⟨l,r⟩ := obstruction hc cx a b j k obs y d
    exact d (s u w j k l r)
  intro p q u w a b j k obs
  exact ⟨move a b j k (fun z r => (obs z r).mp),move j k a b (fun z r => (obs z r).mpr)⟩

/-- Here Y may change with the two input equations. -/
theorem point (hc : Markers (n+1) c)
    (s : ∀ p q u w, Input (n+1) p → Input (n+1) q → Input (n+1) u → Input (n+1) w →
      Answer n x p q → ¬ Answer n x u w →
      ∃ y, Closed y ∧ Answer n y p q ∧ ¬ Answer n y u w ∧
        ¬ (Ubiquitous (sub (row n y) u) ∧ Ubiquitous (sub (row n y) w))) :
    Point Closed (n+1) c x := by
  have move {p q u w} (a : Input (n+1) p) (b : Input (n+1) q)
      (j : Input (n+1) u) (k : Input (n+1) w)
      (obs : ∀ z, Closed z → Bit c z p q → Bit c z u w)
      (v : Answer n x p q) : Answer n x u w := by
    apply Classical.byContradiction
    intro d
    obtain ⟨y,cy,r,m,g⟩ := s p q u w a b j k v d
    exact g (obstruction hc cy a b j k (fun z l => obs z l.2.1) r m)
  intro p q u w a b j k obs
  exact ⟨move a b j k (fun z r => (obs z r).mp),move j k a b (fun z r => (obs z r).mpr)⟩

end FrontierResearch.Hierarchy.Permanent
