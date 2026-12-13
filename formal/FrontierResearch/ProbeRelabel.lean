import FrontierResearch.ProbeLocal

/-! Equality of two labels is invariant under swapping names. Two
swaps per coordinate suffice to move any pair to any other pair with
the same equality pattern. -/
namespace FrontierResearch.Probe

def swapLabel (a b x : Nat) : Nat := if x = a then b else if x = b then a else x

theorem swapTwice (a b x) : swapLabel a b (swapLabel a b x) = x := by
  unfold swapLabel
  repeat' split
  all_goals omega

def move (a b c d : Nat) (x : Nat) :=
  swapLabel (swapLabel a c b) d (swapLabel a c x)

theorem moveInj {a b c d u v} :
    move a b c d u = move a b c d v ↔ u = v := by
  refine ⟨fun e => ?_,fun e => e ▸ rfl⟩
  have h := congrArg (swapLabel a c) (congrArg (swapLabel (swapLabel a c b) d) e)
  simpa only [move,swapTwice] using h

theorem movePair {a b c d} (e : a = b ↔ c = d) :
    move a b c d a = c ∧ move a b c d b = d := by
  have k : swapLabel a c a = c := by simp [swapLabel]
  have j : c = swapLabel a c b ↔ a = b := by
    refine ⟨fun h => ?_,fun h => by rw [← h,k]⟩
    simpa only [swapTwice] using congrArg (swapLabel a c) (k.trans h)
  unfold move
  rw [k]
  by_cases h : a = b
  · rw [← j.mpr h,← e.mp h]
    simp [swapLabel]
  · have l := mt j.mp h
    have r := mt e.mpr h
    constructor
    · exact (if_neg l).trans (if_neg r)
    · simp [swapLabel]

variable {ι : Type}

/-- Four vectors specify two swaps in each coordinate. -/
def shift (a b c d u : ι → Nat) : ι → Nat := fun i => move (a i) (b i) (c i) (d i) (u i)

/-- Equality bits of two vectors determine equality of original labels. -/
def Determines (R : Nat → (ι → Nat) → Prop) :=
  ∀ ⦃x y z w a b c d⦄, R x a → R y b → R z c → R w d →
    (∀ i, a i = b i ↔ c i = d i) → (x = y ↔ z = w)

/-- For each relabeling there must be a decoder on the union of the
old and new vectors, consistent with a function on the old outputs. -/
def Covariant (R : Nat → (ι → Nat) → Prop) :=
  ∀ a b c d, ∃ (D : (ι → Nat) → Nat) (g : Nat → Nat),
    ∀ x u, R x u → D u = x ∧ D (shift a b c d u) = g x

theorem Determines.single {R : Nat → (ι → Nat) → Prop} (h : Determines R)
    {x y a} (p : R x a) (q : R y a) : x = y :=
  (h p p p q (fun _ => Iff.rfl)).mp rfl

theorem functionOf {α : Type} (R : α → Nat → Prop)
    (single : ∀ ⦃x y z⦄, R x y → R x z → y = z) :
    ∃ f : α → Nat, ∀ x y, R x y → f x = y := by
  obtain ⟨f,h⟩ := selectValue R 0
  exact ⟨f,fun x y a => single (h x y a) a⟩

theorem Determines.covariant {R : Nat → (ι → Nat) → Prop} (h : Determines R) :
    Covariant R := by
  intro a b c d
  let π := shift a b c d
  have bits (u v) (i : ι) : u i = v i ↔ π u i = π v i := moveInj.symm
  let forced (x y) := ∃ u, R x u ∧ R y (π u)
  have unique : ∀ ⦃x y z⦄, forced x y → forced x z → y = z := by
    rintro x y z ⟨u,p,q⟩ ⟨v,s,t⟩
    exact (h p s q t (bits u v)).mp rfl
  obtain ⟨g,e⟩ := functionOf forced unique
  let both (v y) := R y v ∨ ∃ u x, R x u ∧ π u = v ∧ g x = y
  have agree : ∀ ⦃v y z⦄, both v y → both v z → y = z := by
    rintro v y z (p|⟨u,x,p,rfl,rfl⟩) (q|⟨w,t,q,k,rfl⟩)
    · exact h.single p q
    · exact (e t y ⟨w,q,k.symm ▸ p⟩).symm
    · exact e x z ⟨u,p,q⟩
    · have same : w = u := funext fun i => (bits _ _ i).mpr (congrFun k i)
      subst w
      exact congrArg g (h.single p q)
  obtain ⟨D,f⟩ := functionOf both agree
  exact ⟨D,g,fun x u p => ⟨f _ _ (.inl p),f _ _ (.inr ⟨u,x,p,rfl,rfl⟩)⟩⟩

theorem Covariant.transfer {R : Nat → (ι → Nat) → Prop} (h : Covariant R)
    {x y z a b c d} (p : R x a) (q : R x b) (s : R y c) (t : R z d)
    (bits : ∀ i, a i = b i ↔ c i = d i) : y = z := by
  obtain ⟨D,g,e⟩ := h a b c d
  have u : shift a b c d a = c := funext fun i => (movePair (bits i)).1
  have v : shift a b c d b = d := funext fun i => (movePair (bits i)).2
  have same := (e _ _ p).2.trans (e _ _ q).2.symm
  rwa [u,v,(e _ _ s).1,(e _ _ t).1] at same

theorem covarianceIff {R : Nat → (ι → Nat) → Prop} : Determines R ↔ Covariant R := by
  refine ⟨Determines.covariant,fun h x y z w a b c d p q s t bits => ?_⟩
  exact ⟨fun e => h.transfer p (e.symm ▸ q) s t bits,
    fun e => h.transfer s (e.symm ▸ t) p q fun i => (bits i).symm⟩

end FrontierResearch.Probe
