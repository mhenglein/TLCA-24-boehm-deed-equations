import FrontierResearch.Certificate.Constant
import FrontierResearch.Certificate.Lower
import FrontierResearch.Divergence
import FrontierResearch.Information

/-! A closed row which singles out exactly the last prefix variable.
No bound on the size or the arity of its arguments is needed. -/
namespace FrontierResearch.Negative
open T Diagram Probe Rows Trace Candidate Plotkin Existence Information
local infixl:72 " ⬝ " => T.ap

/-- Convert a closed row into one clean deed, before choosing the bodies. -/
theorem realize {m c} (hc : Markers m c) (a : Env) (ca : ∀ i, i < m → Closed (a i)) :
    ∃ s, CleanDeed s ∧ ∀ p q, Input m p → Input m q →
      (oracle c p q s ↔ sub a p ≈β sub a q) := by
  obtain ⟨d,hd,r⟩ := Observe.decoder hc
  obtain ⟨_,g⟩ := DeedProbe.simulation hc.closed hc.nf
  obtain ⟨k,l,j⟩ := g _ (viaScope hd (tableScope ca))
  have rd := viaReads r a
  refine ⟨_,⟨k,l⟩,?_⟩
  intro p q hp hq
  exact (changeSides ((normalize hp hc).1.app (.refl _))
    ((normalize hq hc).1.app (.refl _))).symm.trans
    (Rows.encoded hp hq (a:=a) (fun i hi => (j i hi).trans (rd i hi)))

theorem discard (u : T) : Absorbs (forever ⬝ u) := by
  intro t
  have a : forever ⬝ u ≈β lam (wk (forever ⬝ u)) := by
    apply Conv.trans (unfoldForever.conv.app (.refl _))
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    simp only [sub,fixed foreverClosed,wk,ren,fixedRen foreverClosed]
    exact .refl _
  apply Conv.trans (a.app (.refl _))
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [dropWk]
  exact .refl _

theorem detector : ∃ f b, Closed f ∧ Closed b ∧ (¬ f ≈β b) ∧ Absorbs b ∧ ∀ u, Closed u → f ⬝ u ≈β b := by
  obtain ⟨h,ch,all,ne⟩ := FrontierResearch.Certificate.Constant.witness
  let f := lam (forever ⬝ (h ⬝ v 0))
  have eval (u) : f ⬝ u ≈β forever ⬝ (h ⬝ u) := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [sub,sub,fixed foreverClosed,fixed ch]
    exact .refl _
  refine ⟨f,forever ⬝ (h ⬝ ident),⟨bigger foreverClosed 1,bigger ch 1,
    Nat.zero_lt_succ _⟩,⟨foreverClosed,ch,by simp [ident]⟩,?_,discard _,?_⟩
  · intro e
    exact ne (foreverFaithful (((eval (v 0)).symm.trans (e.app (.refl _))).trans (discard _ _)))
  · exact fun u cu => (eval u).trans ((Conv.refl _).app (all u cu))

theorem bare {m c} (hc : Markers m c) :
    ∃ s, CleanDeed s ∧ ∀ p q, Input m p → Input m q →
      (oracle c p q s ↔ (p = v 0 ↔ q = v 0)) := by
  obtain ⟨f,b,cf,cb,ne,keep,step⟩ := detector
  let a : Env := push f (fun _ => b)
  have cl (i) : Closed (a i) := by cases i <;> first | exact cf | exact cb
  have other {p} (hp : Input m p) (u : p ≠ v 0) : sub a p ≈β b := by
    induction p with
    | v i => cases i; contradiction; exact .refl _
    | lam => exact (hp.2.1 _ rfl).elim
    | ap r t ih =>
      by_cases e : r = v 0
      · subst r; exact step _ (scopeSub hp.1.2 (fun i _ => cl i))
      · have z := ih ⟨hp.1.1,hp.2.2.1,hp.2.2.2.1⟩ e
        exact (z.app (.refl _)).trans (keep _)
  obtain ⟨s,d,g⟩ := realize hc a (fun i _ => cl i)
  refine ⟨s,d,?_⟩
  intro p q hp hq
  rw [g p q hp hq]
  constructor
  · intro e
    constructor
    · rintro rfl
      exact Classical.byContradiction fun u => ne (e.trans (other hq u))
    · rintro rfl
      exact Classical.byContradiction fun u => ne (e.symm.trans (other hp u))
  · intro e
    by_cases h : p = v 0
    · rw [h,e.mp h]; exact .refl _
    exact (other hp h).trans (other hq (h ∘ e.mpr)).symm

end FrontierResearch.Negative
