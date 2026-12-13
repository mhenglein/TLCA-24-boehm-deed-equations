import FrontierResearch.Existence.Limit

/-! Stopping on genuine instances. The tests can be asked in a fixed
order. Recognising a decisive prefix need not be computable. -/
namespace FrontierResearch.Existence
open Diagram

def Same (k : Nat) (f g : Reply) :=
  ∀ s, Closed s → number s < k → (f s ↔ g s)

def Short (f g : Reply) (ss : List T) :=
  ∀ s ∈ ss, Closed s → (f s ↔ g s)

theorem finitePrefix (k) :
    ∃ ss : List T, ∀ f g, Short f g ss → Same k f g := by
  refine ⟨(List.range k).map term,?_⟩
  intro f g h s cl lt
  exact h s (List.mem_map.mpr ⟨_,List.mem_range.mpr lt,termNumber s⟩) cl

def Certificate (m : Nat) (c : Env) (D : T → T → Prop) (p q : T) :=
  ∃ ss : List T, ∀ u v, D u v → Short (oracle c p q) (oracle c u v) ss →
    (HasSolution m p q ↔ HasSolution m u v)

/-- A finite transcript can force a positive answer with just one query. -/
theorem positive {n c D p q} (hc : Markers (n+1) c)
    (clean : ∀ u v, D u v → CleanInput (n+1) u ∧ CleanInput (n+1) v)
    (d : D p q) (h : HasSolution (n+1) p q) : Certificate (n+1) c D p q := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨s,cl,a⟩ := Probe.singleton hc x
  refine ⟨[s],?_⟩
  intro u v j same
  obtain ⟨l,r⟩ := clean _ _ d
  obtain ⟨g,k⟩ := clean _ _ j
  have yes := (a p q l.body r.body).mpr e
  exact iff_of_true ⟨x,hx,e⟩ ⟨x,hx,(a u v g.body k.body).mp
    ((same s (by simp) cl).mp yes)⟩

/-- At stage k and answer b, every instance still possible has answer b. -/
def Certain (m : Nat) (c : Env) (D : T → T → Prop) (f : Reply) (k : Nat) (b : Prop) :=
  ∀ u v, D u v → Same k f (oracle c u v) → (b ↔ HasSolution m u v)

theorem certainSame {m c D f g k b} (e : Same k f g) :
    Certain m c D f k b ↔ Certain m c D g k b := by
  exact ⟨fun h u v d j => h u v d fun s a l => (e s a l).trans (j s a l),
    fun h u v d j => h u v d fun s a l => (e s a l).symm.trans (j s a l)⟩

theorem correct {m c D p q k b} (d : D p q)
    (h : Certain m c D (oracle c p q) k b) : b ↔ HasSolution m p q :=
  h p q d fun _ _ _ => Iff.rfl

theorem termination {m c D p q} (d : D p q) :
    (∃ k b, Certain m c D (oracle c p q) k b) ↔ Certificate m c D p q := by
  constructor
  · rintro ⟨k,b,h⟩
    obtain ⟨ss,a⟩ := finitePrefix k
    exact ⟨ss,fun u v j e => (correct d h).symm.trans (h _ _ j (a _ _ e))⟩
  · rintro ⟨ss,a⟩
    obtain ⟨k,z⟩ := common (F:=fun s j => number s < j) ss
      (fun s _ => ⟨number s+1,fun _ x => x⟩)
    exact ⟨k,HasSolution m p q,fun u v j e => a _ _ j fun s hs cl =>
      e s cl (z k (Nat.le_refl _) s hs)⟩

/-- Any correct adaptive run supplies a certificate by recording its path.
Conversely the fixed prefix test suffices if each negative has one. -/
theorem genuine {n c D} (hc : Markers (n+1) c)
    (clean : ∀ u v, D u v → CleanInput (n+1) u ∧ CleanInput (n+1) v) :
    (∀ p q, D p q → ∃ k b, Certain (n+1) c D (oracle c p q) k b) ↔
    (∀ p q, D p q → ¬ HasSolution (n+1) p q → Certificate (n+1) c D p q) := by
  constructor
  · exact fun h p q d _ => (termination d).mp (h p q d)
  · intro h p q d
    apply (termination d).mpr
    exact (Classical.em _).elim (positive hc clean d) (h p q d)

end FrontierResearch.Existence
