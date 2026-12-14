import FrontierResearch.Hierarchy.PointHandler

/-! Evaluate the three guards at a single row. The projection and
the lower bound both work even when the row has just one slot. -/
namespace FrontierResearch.Hierarchy.OneName
open T Plotkin Rows Probe Trace
local infixl:72 " ⬝ " => T.ap

def seat (b y) := b ⬝ (b ⬝ ignore delta ⬝ delta ⬝ y)
def fixedSide (b d x) := d ⬝ (key b d ⬝ x)
def varying (b d h x) := d ⬝ (query b d h ⬝ x)
def joint (b d h x y) := fixedSide b d x ⬝ (query b d h ⬝ y)

def AtRow (b d h) (all : Prop) :=
  let clean := fixedSide b d d ≈β fixedSide b d ident
  let expanded := fixedSide b d d ≈β fixedSide b d (eta d)
  let bit := varying b d h d ≈β varying b d h (eta d)
  (bit → expanded) ∧
    (joint b d h d d ≈β joint b d h ident (eta d) →
      joint b d h d d ≈β joint b d h ident d) ∧
    (all → (clean ∨ expanded → bit) ∧
      (joint b d h d d ≈β joint b d h ident d →
        joint b d h d d ≈β joint b d h ident (eta d)))

def UniversalTest (u w) := ∀ x, Closed x → u ⬝ x ≈β w ⬝ x

theorem outer {d k x y} (r : Rigid d) :
    d ⬝ (k ⬝ x) ≈β d ⬝ (k ⬝ y) ↔ k ⬝ x ≈β k ⬝ y :=
  ⟨fun e => (cancel r r e).2,fun e => (Conv.refl _).app e⟩

theorem packed {b d} (r : Rigid d) (h y) :
    joint b d h d d ≈β joint b d h ident y ↔
      fixedSide b d d ≈β fixedSide b d ident ∧ varying b d h d ≈β varying b d h y := by
  unfold joint varying
  rw [outer r]
  exact ⟨cancel (rigidApp r _) (rigidApp r _),fun ⟨a,e⟩ => a.app e⟩

theorem compareRigid {b r u w} (a : Closed u) (l : Closed w) (g : Rigid (b ⬝ r)) :
    let d := b ⬝ r
    let h := test u w
    (varying b d h d ≈β varying b d h (eta d) → fixedSide b d d ≈β fixedSide b d (eta d)) ∧
      (u ⬝ (b ⬝ ident) ≈β w ⬝ (b ⬝ ident) →
        fixedSide b d d ≈β fixedSide b d ident ∨ fixedSide b d d ≈β fixedSide b d (eta d) →
          varying b d h d ≈β varying b d h (eta d)) := by
  intro d h
  have gd : Rigid d := g
  simp only [fixedSide,varying,outer gd]
  rcases casesOf g with s|s|s
  · have f : Rigid (key b d) := s _ (fun x => transport (discard d x) g)
    have j : Rigid (query b d h) := s _ (fun x =>
      transport (takeArg d _ x) (rigidApp g _))
    exact ⟨fun e => (g _ (cancel j j e).2).elim,fun _ e => e.elim
      (fun t => (g _ (cancel f f t).2).elim) (fun t => (g _ (cancel f f t).2).elim)⟩
  · exact ⟨fun _ => (s _ _).trans (s _ _).symm,fun _ _ => (s _ _).trans (s _ _).symm⟩
  · exact ⟨fun _ => (((s _).app (.refl _)).trans (discard d d)).trans
      (((s _).app (.refl _)).trans (discard d _)).symm,
      fun e _ => (testIff a l g s).mpr e⟩

def supply (x) := lam (v 0 ⬝ wk x)

theorem supplyClosed {x} (c : Closed x) : Closed (supply x) :=
  ⟨Nat.zero_lt_succ _,scopeRen c (by intros;omega)⟩

theorem supplied (x t) : supply x ⬝ t ≈β t ⬝ x := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [sub,dropWk]
  exact .refl _

theorem readsSupply (x) : ReadsOne (supply x) :=
  fun t => (supplied x _).trans (discard t x)

theorem rigidSeat (x y) : Rigid (seat (supply x) y) := by
  have e := ((readsSupply x delta).app (.refl delta)).app (.refl y)
  exact transport ((supplied x _).trans (e.app (.refl x))) (rigidApp (rigidApp rigidLoop _) _)

theorem compareAll {b u w} (a : Closed u) (l : Closed w) (c : Closed b) (y) :
    AtRow b (seat b y) (test u w) (UniversalTest u w) := by
  let d := seat b y
  let h := test u w
  by_cases e : ∃ t, d ≈β lam t
  · obtain ⟨t,e⟩ := e
    have j : d ≈β eta d := e.trans ((etaLam t).symm.trans (etaCongr e.symm))
    have z : joint b d h ident d ≈β joint b d h ident (eta d) :=
      (Conv.refl _).app ((Conv.refl _).app j)
    exact ⟨fun _ => (Conv.refl _).app ((Conv.refl _).app j),fun p => p.trans z.symm,
      fun _ => ⟨fun _ => (Conv.refl _).app ((Conv.refl _).app j),fun p => p.trans z⟩⟩
  · have r : Rigid d := fun t j => e ⟨t,j⟩
    obtain ⟨p,q⟩ := compareRigid a l (b:=b) (r:=b ⬝ ignore delta ⬝ delta ⬝ y) r
    refine ⟨p,fun t => (packed r h d).mpr ⟨((packed r h _).mp t).1,.refl _⟩,?_⟩
    intro all
    have f := q (all _ ⟨c,DeedProbe.safeI.1⟩)
    refine ⟨f,fun t => ?_⟩
    have i := ((packed r h d).mp t).1
    exact (packed r h _).mpr ⟨i,f (.inl i)⟩

theorem challenge {u w} (a : Closed u) (l : Closed w) (x y) :
    let b := supply x
    let d := seat b y
    let h := test u w
    fixedSide b d d ≈β fixedSide b d ident ∧ fixedSide b d d ≈β fixedSide b d (eta d) ∧
      joint b d h d d ≈β joint b d h ident d ∧
      (varying b d h d ≈β varying b d h (eta d) ↔ u ⬝ x ≈β w ⬝ x) ∧
      (joint b d h d d ≈β joint b d h ident (eta d) ↔ u ⬝ x ≈β w ⬝ x) := by
  intro b d h
  have r : Rigid d := rigidSeat x y
  have f (t) : key b d ⬝ t ≈β d :=
    ((readsSupply x _).app (.refl t)).trans (discard ..)
  have g (t) : fixedSide b d d ≈β fixedSide b d t := (Conv.refl d).app ((f d).trans (f t).symm)
  have j := (supplied x ident).trans (identity x)
  have i : varying b d h d ≈β varying b d h (eta d) ↔ u ⬝ x ≈β w ⬝ x :=
    (outer r).trans ((testIff a l r (readsSupply x)).trans
      (changeSides ((Conv.refl _).app j) ((Conv.refl _).app j)))
  exact ⟨g _,g _,(packed r h _).mpr ⟨g _,.refl _⟩,i,
    (packed r h _).trans ⟨fun t => i.mp t.2,fun t => ⟨g _,i.mpr t⟩⟩⟩

end FrontierResearch.Hierarchy.OneName
