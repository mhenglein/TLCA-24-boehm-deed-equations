import FrontierResearch.Semidecision.Probes

namespace FrontierResearch.Semi
open T Program Probe Diagram Diagonal DeedProbe Information
local infixl:72 " ⬝ " => T.ap

/-- If the tested input admits a genuine collision at X, a probe that
distinguishes every pair cannot suffice. -/
theorem mustSeparate {n c x good s} (a : good (v 0)) (b : good (v 0 ⬝ v 0))
    (sep : ∀ p q, good p → good q → (Solves (normalized c p) (normalized c q) s ↔ p = q))
    (h : Enough good (n+2) c x s) : Separating good (n+2) x := by
  intro p q i j e
  apply Classical.byContradiction
  intro no
  apply (Probe.controls n x).2.2.2
  refine (h _ _ _ _ i j a b ?_).mp e
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact (sep _ _ i j).trans ((iff_of_false no (by simp)).trans (sep _ _ a b).symm)

theorem insufficient {n c x D good} (hc : Markers (n+2) c)
    (dom : ∀ s, CleanDeed s → D s)
    (clean : ∀ p, good p → CleanBody (n+2) p)
    (left : good (v 0)) (right : good (v 0 ⬝ v 0))
    (bad : ¬ Separating good (n+2) x) :
    ¬ Recognizes D (fun s => ¬ Enough good (n+2) c x s) := by
  obtain ⟨t,ct,l⟩ := Probe.singleton hc x
  obtain ⟨u,cu,inf,_⟩ := exampleAbsorbs
  obtain ⟨xs,r⟩ := DeedProbe.common hc.closed hc.nf
  have m : Maps (gate t u) := (arg.node (litTree _).const).node (litTree _).const
  apply diagonal ((wrapper xs).comp m)
  intro z cz
  have g : Closed (gate t u z) := ⟨⟨cz,Plotkin.bigger ct _⟩,cu⟩
  have e : Enough good (n+2) c x (wrapProbe xs (gate t u z)) ↔
      Enough good (n+2) c x (gate t u z) :=
    Diagonal.replace fun _ _ b d => sameBit hc r g (clean _ b).1 (clean _ d).1
  refine ⟨dom _ (isDeed g r.1),?_,?_⟩
  · intro h reject
    have y : gate t u z ≈β t := by
      apply Conv.trans (((h.app (.refl _)).trans (Rows.identity _)).app (.refl _))
      apply Conv.trans (Par.beta (idle _) (idle _)).conv
      rw [fixed ct]
      exact .refl _
    apply reject
    apply e.mpr
    apply (enoughInvariant good (n+2) c x g ct y).mpr
    exact fun _ _ _ _ b d i j => l.sufficient _ _ _ _
      (clean _ b) (clean _ d) (clean _ i) (clean _ j)
  · intro h accept
    exact bad (mustSeparate left right (fun _ _ b d =>
      separator hc g h inf (clean _ b).1 (clean _ d).1) (e.mp accept))

/-- At separating candidates, failure has a finite positive witness.
Enumerate distinct clean pairs and search for a common reduct. -/
theorem witness {m c x good s} (sep : Separating good m x) :
    ¬ Enough good m c x s ↔
    ∃ p q, good p ∧ good q ∧ p ≠ q ∧ Solves (normalized c p) (normalized c q) s := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro neg
    have eq (p q) (a : good p) (b : good q) :
        Solves (normalized c p) (normalized c q) s ↔ Solves (wrap m p) (wrap m q) x := by
      constructor
      · intro h
        have e : p = q := Classical.byContradiction fun j => neg ⟨p,q,a,b,j,h⟩
        rw [e]; exact .refl _
      · intro h
        rw [sep _ _ a b h]; exact .refl _
    exact no fun p q u w a b d e f =>
      (eq p q a b).symm.trans ((f _ (by simp)).trans (eq u w d e))
  · rintro ⟨p,q,a,b,j,h⟩ e
    apply j
    apply sep p q a b
    refine (e p p p q a a a b ?_).mp (.refl _)
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact iff_of_true (.refl _) h

theorem atI {n c D good} (hc : Markers (n+2) c)
    (dom : ∀ s, CleanDeed s → D s)
    (clean : ∀ p, good p → CleanBody (n+2) p)
    (all : ∀ p, CleanInput (n+2) p → good p) :
    ¬ Recognizes D (Enough good (n+2) c ident) ∧
    ¬ Recognizes D (fun s => ¬ Enough good (n+2) c ident s) := by
  obtain ⟨a,b,_⟩ := Probe.controls n ident
  refine ⟨sufficient hc safeI.1 dom clean (all _ a) (all _ b),
    insufficient hc dom clean (all _ a) (all _ b) ?_⟩
  intro sep
  have u : CleanInput (n+2) (v (n+1)) :=
    ⟨by simp [Input,Neutral,Head],(Universal.countZero _).mp
      (by rw [Universal.countWrap (by rfl)]; rfl)⟩
  have w : CleanInput (n+2) (v (n+1) ⬝ v (n+1)) :=
    ⟨by simp [Input,Neutral,Head],(Universal.countZero _).mp
      (by rw [Universal.countWrap (by rfl)]; rfl)⟩
  have e := sep _ _ (all _ u) (all _ w) (originalRow.mpr (by
    simp only [sub,first safeI.1]
    exact (Rows.identity ident).symm))
  cases e

end FrontierResearch.Semi
