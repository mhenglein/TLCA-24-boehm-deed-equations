import FrontierResearch.Simple81.Orbit

/-! Two- and three-element cyclic tests. Their composition preserves
multiplicity, including when coordinates coincide. -/
namespace FrontierResearch.Simple81.Orbit
open T Plotkin Trace Hierarchy.Rotation
local infixl:72 " ⬝ " => T.ap

theorem iterCongr {x y} (f) (a : x ≈β y) (i) : iter f x i ≈β iter f y i := by
  induction i with
  | zero => exact a
  | succ i ih => exact (Conv.refl _).app ih

/-- If the target lies on a cycle, an intersection must reach it. -/
theorem visit {f x y k} (p : iter f y (k+1) ≈β y) (h : seek f x ≈β seek f y) :
    ∃ i, iter f x i ≈β y := by
  obtain ⟨i,j,e⟩ := (kernel ..).mp h
  induction j generalizing i with
  | zero => exact ⟨_,e⟩
  | succ j ih =>
    have add (z m n) : iter f (iter f z m) n = iter f z (m+n) := by
      induction n with
      | zero => rfl
      | succ n a =>
        change f ⬝ iter f (iter f z m) n = f ⬝ iter f z (m+n)
        rw [a]
    have d := iterCongr f e k
    rw [add,add,show j+1+k = k+1+j by omega,← add y (k+1) j] at d
    exact ih _ (d.trans (iterCongr f p j))

theorem pairInj {x y a b} (e : pair x y ≈β pair a b) : x ≈β a ∧ y ≈β b :=
  ⟨(changeSides (firstOf ..) (firstOf ..)).mp (e.app (.refl _)),
   (changeSides (secondOf ..) (secondOf ..)).mp (e.app (.refl _))⟩

def flip := lam (pair (v 0 ⬝ second) (v 0 ⬝ konst))
def two (x y : T) := seek flip (pair x y)

theorem flipStep (x y) : flip ⬝ pair x y ≈β pair y x := by
  apply Conv.trans (beta ..)
  rw [subPair]
  exact pairCongr (secondOf ..) (firstOf ..)

theorem twoSwap (x y) : two x y ≈β two y x :=
  (advance ..).trans (congr (.refl _) (flipStep ..))

theorem twoCongr {x y a b} (j : x ≈β a) (k : y ≈β b) : two x y ≈β two a b :=
  congr (.refl _) (pairCongr j k)

theorem twoCases {x y a b} (e : two x y ≈β two a b) :
    (x ≈β a ∧ y ≈β b) ∨ (y ≈β a ∧ x ≈β b) := by
  have p : iter flip (pair a b) 2 ≈β pair a b :=
    ((Conv.refl _).app (flipStep ..)).trans (flipStep ..)
  obtain ⟨i,h⟩ := visit p e
  have w : iter flip (pair x y) i ≈β pair x y ∨ iter flip (pair x y) i ≈β pair y x := by
    clear h
    induction i with
    | zero => exact .inl (.refl _)
    | succ _ ih =>
      rcases ih with u|u
      · exact .inr (((Conv.refl _).app u).trans (flipStep ..))
      · exact .inl (((Conv.refl _).app u).trans (flipStep ..))
  exact w.imp (fun u => pairInj (u.symm.trans h)) (fun u => pairInj (u.symm.trans h))

theorem subTwo (s x y) : sub s (two x y) = two (sub s x) (sub s y) := by
  rw [two,subSeek,subPair]
  rfl

theorem tripleCongr {x y z a b c} (j : x ≈β a) (k : y ≈β b) (l : z ≈β c) :
    triple x y z ≈β triple a b c :=
  ((((Conv.refl _).app (j.map wk (fun h => h.rename _))).app
    (k.map wk (fun h => h.rename _))).app (l.map wk (fun h => h.rename _))).abs

theorem tripleInj {x y z a b c} (e : triple x y z ≈β triple a b c) :
    x ≈β a ∧ y ≈β b ∧ z ≈β c := by
  have j (i) (h : i < 3) :=
    (changeSides (ports x y z h) (ports a b c h)).mp (e.app (.refl _))
  exact ⟨j 2 (by decide),j 1 (by decide),j 0 (by decide)⟩

def spin := lam (triple (v 0 ⬝ port 1) (v 0 ⬝ port 0) (v 0 ⬝ port 2))
def three (x y z) := seek spin (triple x y z)

theorem spinStep (x y z) : spin ⬝ triple x y z ≈β triple y z x := by
  apply Conv.trans (beta ..)
  rw [subTriple]
  exact tripleCongr (ports x y z (i:=1) (by decide)) (ports x y z (i:=0) (by decide))
    (ports x y z (i:=2) (by decide))

theorem rotate (x y z) : three x y z ≈β three y z x :=
  (advance ..).trans (congr (.refl _) (spinStep ..))

theorem threeCases {x y z a b c} (e : three x y z ≈β three a b c) :
    (x ≈β a ∧ y ≈β b ∧ z ≈β c) ∨ (y ≈β a ∧ z ≈β b ∧ x ≈β c) ∨
      (z ≈β a ∧ x ≈β b ∧ y ≈β c) := by
  have p : iter spin (triple a b c) 3 ≈β triple a b c :=
    ((Conv.refl _).app (((Conv.refl _).app (spinStep ..)).trans
      (spinStep ..))).trans (spinStep ..)
  obtain ⟨i,h⟩ := visit p e
  let V := iter spin (triple x y z)
  have w : V i ≈β triple x y z ∨ V i ≈β triple y z x ∨ V i ≈β triple z x y := by
    clear h
    induction i with
    | zero => exact .inl (.refl _)
    | succ _ ih =>
      rcases ih with u|u|u
      · exact .inr (.inl (((Conv.refl _).app u).trans (spinStep ..)))
      · exact .inr (.inr (((Conv.refl _).app u).trans (spinStep ..)))
      · exact .inl (((Conv.refl _).app u).trans (spinStep ..))
  rcases w with u|u|u
  · exact .inl (tripleInj (u.symm.trans h))
  · exact .inr (.inl (tripleInj (u.symm.trans h)))
  · exact .inr (.inr (tripleInj (u.symm.trans h)))

def bag (x y z) := two (three x y z) (three z y x)

theorem subBag (s x y z) : sub s (bag x y z) = bag (sub s x) (sub s y) (sub s z) := by
  simp only [bag,subTwo,three,subSeek,subTriple]
  rfl

theorem bagCongr {x y z a b c} (h : x ≈β a) (j : y ≈β b) (k : z ≈β c) :
    bag x y z ≈β bag a b c :=
  twoCongr (congr (.refl _) (tripleCongr h j k)) (congr (.refl _) (tripleCongr k j h))

theorem reverse (x y z) : bag x y z ≈β bag z y x := twoSwap ..

theorem cycle (x y z) : bag x y z ≈β bag y z x :=
  twoCongr (rotate ..) (rotate ..).symm

theorem exchange (x y z) : bag x y z ≈β bag y x z :=
  (cycle ..).trans (reverse ..) |>.trans (cycle ..).symm

/-- Cancel a ground field, keeping both orders of the two remaining ones. -/
theorem ground {k p q x y} (a : ¬k ≈β p) (b : ¬k ≈β q) :
    bag x k y ≈β bag k p q ↔ (x ≈β p ∧ y ≈β q) ∨ (y ≈β p ∧ x ≈β q) := by
  constructor
  · intro h
    rcases twoCases h with ⟨e,_⟩|⟨e,_⟩
    · rcases threeCases e with ⟨_,j,_⟩|⟨_,j,l⟩|⟨_,_,j⟩
      · exact (a j).elim
      · exact .inr ⟨j,l⟩
      · exact (b j).elim
    · rcases threeCases e with ⟨_,j,_⟩|⟨_,j,l⟩|⟨_,_,j⟩
      · exact (a j).elim
      · exact .inl ⟨j,l⟩
      · exact (b j).elim
  · rintro (⟨j,l⟩|⟨j,l⟩)
    · exact (exchange ..).trans (bagCongr (.refl _) j l)
    · exact (cycle ..).trans (bagCongr (.refl _) j l)

end FrontierResearch.Simple81.Orbit
