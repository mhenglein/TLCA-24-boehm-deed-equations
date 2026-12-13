import FrontierResearch.ProbeBinary

/-! A positive criterion. The maps are mathematical functions on syntax.
Only one round of parallel beta is tested, even on divergent terms. -/
namespace FrontierResearch.Probe
open T Diagram

/-- Choose a value on each nonempty fibre, with a fixed default. -/
theorem selectValue {α β : Type} (R : α → β → Prop) (b : β) :
    ∃ f : α → β, ∀ a y, R a y → R a (f a) := by
  classical
  let f (a : α) := if h : ∃ y, R a y then Classical.choose h else b
  refine ⟨f,fun a y h => ?_⟩
  have e : ∃ z, R a z := ⟨y,h⟩
  simpa only [f,dif_pos e] using Classical.choose_spec e

def Stable (f : T → T) := ∀ ⦃x y⦄, Par x y → f x ≈β f y

theorem Stable.respects {f} (h : Stable f) {x y} (e : x ≈β y) : f x ≈β f y := by
  have path : ∀ {n u v}, Run n u v → f u ≈β f v := by
    intro n u v p
    induction p with
    | nil => exact .refl _
    | step a _ ih => exact (h a).trans ih
  obtain ⟨_,_,_,a,b⟩ := e
  exact (path a).trans (path b).symm

def Extends (R : T → T → Prop) :=
  ∃ f : T → T, Stable f ∧ ∀ x y, R x y → f x ≈β y

theorem extendsIff (R : T → T → Prop) :
    Extends R ↔ ∀ x y u v, R x y → R u v → x ≈β u → y ≈β v := by
  constructor
  · rintro ⟨f,s,h⟩ x y u v a b e
    exact (h x y a).symm.trans ((s.respects e).trans (h u v b))
  · intro h
    let fibre := fun k y => ∃ x, name x = k ∧ R x y
    obtain ⟨f,p⟩ := selectValue fibre ident
    refine ⟨fun x => f (name x),fun x y a => ?_,fun x y a => ?_⟩
    · change f (name x) ≈β f (name y)
      rw [names.mpr a.conv]
      exact .refl _
    · obtain ⟨u,e,b⟩ := p (name x) y ⟨x,rfl,a⟩
      exact h _ _ _ _ b a (names.mp e)

/-- A partial graph with two positive extensions. -/
def Split (R : T → T → Prop) := Extends R ∧ Extends (fun y x => R x y)

theorem splitIff (R : T → T → Prop) :
    Split R ↔ ∀ x y u v, R x y → R u v → (y ≈β v ↔ x ≈β u) := by
  rw [Split,extendsIff,extendsIff]
  exact ⟨fun ⟨f,g⟩ x y u v a b => ⟨g _ _ _ _ a b,f _ _ _ _ a b⟩,
    fun h => ⟨fun _ _ _ _ a b => (h _ _ _ _ a b).mpr,
              fun _ _ _ _ a b => (h _ _ _ _ a b).mp⟩⟩

def graph (D : T → Prop) (E : T → T) (x y : T) := D x ∧ y = E x

theorem graphIff {D E} : Faithful D E ↔ Split (graph D E) := by
  rw [splitIff]
  constructor
  · rintro h x _ u _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact h x u a b
  · exact fun h _ _ a b => h _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩

def LocalTest (n : Nat) (d : Env) :=
  Action (n+1) (row n ident) d (Scope n) (induced n d) ∧
  Split (graph (Scope n) (induced n d))

theorem localCriterion {n c s} (hc : Markers (n+2) c) :
    Sufficient (CleanInput (n+2)) (n+2) c ident [s] ↔
      LocalTest (n+1) (readings s c) := by
  rw [identityCriterion hc,IdentityTest,LocalTest,graphIff]

theorem bothOutcomes {n c} (hc : Markers (n+2) c) :
    (∃ s, Closed s ∧ LocalTest (n+1) (readings s c)) ∧
    (∃ s, Closed s ∧ ¬ LocalTest (n+1) (readings s c)) := by
  obtain ⟨s,a,b⟩ := singleton hc ident
  obtain ⟨t,u,_,_,_,v⟩ := conditionsInsufficient hc
  exact ⟨⟨s,a,(localCriterion hc).mp (restrict b.sufficient)⟩,
    ⟨t,u,fun g => v ((localCriterion hc).mpr g)⟩⟩

end FrontierResearch.Probe
