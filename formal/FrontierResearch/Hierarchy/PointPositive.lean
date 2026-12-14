import FrontierResearch.Hierarchy.PointNode

/-! One closed tuple suffices at or above the shorter root
length. Unrestricted inclusion separates into one positive
join and assignments of strictly smaller order. -/
namespace FrontierResearch.Hierarchy.Slide
open T Rows Plotkin Candidate
local infixl:72 " ⬝ " => T.ap

variable {b : Law} {n : Nat} {p q x : T} {c : Env}

theorem Law.exposes (b : Law) : Exposes b.k (b.closedRow b.n) := by
  rw [closedRow,actual,if_pos rfl]
  exact ⟨_,.refl _⟩

theorem Law.common (l : Normal b.firstSide) (r : Normal b.secondSide)
    (s : Normal p) (t : Normal q) :
    sub b.closedRow p ≈β sub b.closedRow q ↔
      ∀ σ, Exposes b.k (σ b.n) → b.holds σ → sub σ p ≈β sub σ q :=
  ⟨fun e _ o h => Law.reflect o h l r s t e,fun all => all _ b.exposes b.keeps⟩

theorem Law.remainder (hc : Markers n c)
    (l : Input n b.firstSide) (r : Input n b.secondSide) (s : Input n p) (t : Input n q) :
    EncodedInclusion c b.firstSide b.secondSide p q ↔
      sub b.closedRow p ≈β sub b.closedRow q ∧
        ∀ σ, (∀ i, i < n → Closed (σ i)) → (¬ Exposes b.k (σ b.n)) →
          b.holds σ → sub σ p ≈β sub σ q := by
  rw [relation hc l r s t]
  constructor
  · intro h
    exact ⟨h b.closedRow (fun i _ => b.closed i) b.keeps,fun σ a _ => h σ a⟩
  · rintro ⟨g,f⟩ σ a h
    by_cases j : Exposes b.k (σ b.n)
    · exact Law.reflect j h l.2.2 r.2.2 s.2.2 t.2.2 g
    · exact f σ a j h

theorem Law.zero (hc : Markers n c)
    (l : Input n b.firstSide) (r : Input n b.secondSide) (s : Input n p) (t : Input n q)
    (h : b.k = 0) : EncodedInclusion c b.firstSide b.secondSide p q ↔
      sub b.closedRow p ≈β sub b.closedRow q := by
  rw [Law.remainder hc l r s t]
  refine and_iff_left ?_
  intro σ _ e
  exact (e (by rw [h]; exact ⟨_,.refl _⟩)).elim

theorem Law.deed (hc : Markers n c) (l : Input n b.firstSide) (r : Input n b.secondSide) :
    ∃ d, Information.CleanDeed d ∧
      Solves (normalized c b.firstSide) (normalized c b.secondSide) d ∧
      ∀ p q, Input n p → Input n q →
        (Solves (normalized c p) (normalized c q) d ↔
          ∀ σ, Exposes b.k (σ b.n) → b.holds σ → sub σ p ≈β sub σ q) := by
  obtain ⟨v,cv,h⟩ := Observe.decoder hc
  let z := via v (table n b.closedRow)
  have cz : Closed z := viaScope cv (tableScope (fun i _ => b.closed i))
  obtain ⟨xs,g⟩ := DeedProbe.common hc.closed hc.nf
  let d := DeedProbe.wrapProbe xs z
  have j : Reads n c d b.closedRow :=
    fun i hi => (DeedProbe.readingsEq g cz i hi).trans (viaReads h _ i hi)
  have agrees {p q} (u : Input n p) (w : Input n q) :
      Solves (normalized c p) (normalized c q) d ↔ sub b.closedRow p ≈β sub b.closedRow q :=
    (Diagram.codes hc u w d).symm.trans (encoded u w j)
  exact ⟨d,DeedProbe.isDeed cz g.1,(agrees l r).mpr b.keeps,fun _ _ u w =>
    (agrees u w).trans (Law.common l.2.2 r.2.2 u.2.2 w.2.2)⟩

theorem Law.transfer (hc : Markers (n+1) c)
    (l : Input (n+1) b.firstSide) (r : Input (n+1) b.secondSide)
    (s : Input (n+1) p) (t : Input (n+1) q)
    (incl : EncodedInclusion c b.firstSide b.secondSide p q)
    (o : Exposes b.k (FrontierResearch.row n x b.n))
    (yes : Solves (wrap (n+1) b.firstSide) (wrap (n+1) b.secondSide) x) :
    Solves (wrap (n+1) p) (wrap (n+1) q) x := by
  obtain ⟨d,g,h,f⟩ := Law.deed hc l r
  exact Probe.originalRow.mpr ((f _ _ s t).mp (incl d g.1.1 h) _ o (Probe.originalRow.mp yes))

end FrontierResearch.Hierarchy.Slide
