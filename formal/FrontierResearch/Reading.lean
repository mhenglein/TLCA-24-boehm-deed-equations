import FrontierResearch.Diagonal
import FrontierResearch.Translator

/-! Statements for the paper, with the raw D of the problem sheet.
Here n counts the binders remaining after supplying a candidate. -/
namespace FrontierResearch.Reading
open T Diagram Candidate Information Probe
local infixl:72 " ⬝ " => T.ap

/-- Theorem 3, with no use of a normalized code in the conclusion. -/
theorem translator {n c} (hc : Markers (n+1) c) :
    ∃ t, Closed t ∧
      (∀ x y, Closed x → Closed y → (t ⬝ x ≈β t ⬝ y ↔ x ≈β y)) ∧
      ∀ x, Closed x → Closed (t ⬝ x) ∧
        ∀ p q, CleanBody (n+1) p → CleanBody (n+1) q →
          (Solves (wrap (n+1) p) (wrap (n+1) q) x ↔
            Rows.Enc (n+1) c p q (t ⬝ x)) := by
  obtain ⟨t,_,ct,_,faithful,h⟩ := Probe.translation hc
  refine ⟨t,ct,faithful,fun x cx => ⟨(h x cx).1,?_⟩⟩
  intro p q a b
  exact ((h x cx).2.2 p q a b).symm.trans (codes hc a.1 b.1 _).symm

/-- Realize a closed row by one η-free deed, before the input bodies. -/
theorem realize {m c} (hc : Markers m c) (a : Assignment m) :
    ∃ s, CleanDeed s ∧ ∀ p q, Input m p → Input m q →
      (Rows.Enc m c p q s ↔ sub a.val p ≈β sub a.val q) := by
  obtain ⟨d,cd,r⟩ := Observe.decoder hc
  obtain ⟨xs,g⟩ := DeedProbe.common hc.closed hc.nf
  let t := via d (table m a.val)
  have ct : Closed t := viaScope cd (tableScope a.property)
  refine ⟨_,DeedProbe.isDeed ct g.1,fun p q u w => ?_⟩
  exact (codes hc u w _).trans ((DeedProbe.sameBit hc g ct u w).trans
    ((codes hc u w t).symm.trans (Rows.encoded u w (viaReads r a.val))))

/-- The two tests are chosen independently of the inputs. There is
no claim that they are distinct or that one could never suffice. -/
theorem twoDeeds {n c x} (hc : Markers (n+1) c) (h : Shell x) :
    ∃ s t, CleanDeed s ∧ CleanDeed t ∧ ∀ p q, Input (n+1) p → Input (n+1) q →
      (Solves (wrap (n+1) p) (wrap (n+1) q) x ↔
        Rows.Enc (n+1) c p q s ∧ Rows.Enc (n+1) c p q t) := by
  obtain ⟨s,hs,a⟩ := realize hc (taggedRow n x h.closed 0)
  obtain ⟨t,ht,b⟩ := realize hc (taggedRow n x h.closed 1)
  refine ⟨s,t,hs,ht,fun p q u w => ?_⟩
  rw [a p q u w,b p q u w,twoRows h u w]
  refine ⟨fun f => ⟨f 0 (by decide),f 1 (by decide)⟩,fun j k hk => ?_⟩
  have z : k = 0 ∨ k = 1 := by omega
  rcases z with rfl|rfl
  · exact j.1
  · exact j.2

/-- A single statement for positive finite orders and infinity,
including both negative head-form controls. -/
theorem divergence {n c} (hc : Markers (n+2) c) (d : Option Nat) :
    let level := match d with
      | some k => Order (k+1)
      | none => InfiniteOrder
    ∃ x y, Closed x ∧ Closed y ∧ level x ∧ level y ∧ ¬ HasHead x ∧ ¬ HasHead y ∧
      Point Closed (n+2) c x ∧ ¬ Point Closed (n+2) c y := by
  cases d with
  | some k => exact splitFinite hc k
  | none =>
    obtain ⟨x,y,a,b,l,r,e,f⟩ := splitInfinite hc
    exact ⟨x,y,a,b,l,r,infiniteNoHead l,infiniteNoHead r,e,f⟩

end FrontierResearch.Reading
