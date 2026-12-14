import FrontierResearch.Hierarchy.Program

/-! Use the same input program to produce a candidate and an eta-free
deed. The candidate varies in this reduction. The marker list does not. -/
namespace FrontierResearch.Hierarchy
open T Rows Candidate Probe Plotkin Diagram Diagonal DeedProbe Program Information
local infixl:72 " ⬝ " => T.ap

def slots (n : Nat) (x : T) : Env := fun i => if i = n then x else labels 0 i

theorem closedSlots {x} (cx : Closed x) (n i) : Closed (slots n x i) := by
  unfold slots
  split
  · exact cx
  · exact tagClosed _

theorem compiler {n c} (hc : Markers (n+1) c) :
    ∃ f : T → T, Maps f ∧ ∀ x, Closed x → CleanDeed (f x) ∧
      ∀ p q, Input (n+1) p → Input (n+1) q →
        (Solves (normalized c p) (normalized c q) (f x) ↔
          sub (slots n x) p ≈β sub (slots n x) q) := by
  obtain ⟨d,hd,r⟩ := Observe.decoder hc
  obtain ⟨xs,g⟩ := DeedProbe.common hc.closed hc.nf
  have comp : Maps (fun x => table (n+1) (slots n x)) := by
    apply Semi.compileTable
    intro i
    by_cases e : i = n
    · simpa only [slots,if_pos e] using (arg (α:=T))
    · simpa only [slots,if_neg e] using ((litTree (labels 0 i)).const (α:=T))
  let s x := via d (table (n+1) (slots n x))
  have code : Maps s := ((Semi.weaken comp).node (litTree _).const).binder
  refine ⟨fun x => wrapProbe xs (s x),(wrapper _).comp code,?_⟩
  intro x cx
  have cl : Closed (s x) := viaScope hd (tableScope fun i _ => closedSlots cx n i)
  refine ⟨isDeed cl g.1,?_⟩
  intro p q a b
  exact (sameBit hc g cl a b).trans
    ((codes hc a b _).symm.trans (encoded a b (viaReads r (slots n x))))

theorem slotsTest {a n p q} (d : Stream a) (u : Input (n+1) p) (w : Input (n+1) q) :
    sub (slots n (a 0)) p ≈β sub (slots n (a 0)) q ↔
      Solves (wrap (n+1) p) (wrap (n+1) q) (a 0) := by
  have same {i} (h : i < n+1) :
      slots n (a 0) i = (taggedRow n (a 0) (d.closed 0) 0).val i := by
    by_cases e : i = n
    · simp only [slots,taggedRow,e,first (d.closed 0),fixed (d.closed 0),↓reduceIte]
    · simp only [slots,if_neg e,taggedRow,tail (show i < n by omega),sub]
  rw [agree u.1 (q:=(taggedRow n (a 0) (d.closed 0) 0).val)
    (s:=slots n (a 0)) (fun _ h => same h),
    agree w.1 (q:=(taggedRow n (a 0) (d.closed 0) 0).val)
    (s:=slots n (a 0)) (fun _ h => same h)]
  exact (oneRow d u w).symm

theorem joint {n c} (hc : Markers (n+2) c) :
    ∃ f : T → T, Maps f ∧ ∀ z P, Tests z P →
      CleanDeed (f z) ∧ ∀ good : T → Prop,
      (∀ p, CleanInput (n+2) p → good p) → (∀ p, good p → Input (n+2) p) →
      (Enough good (n+2) c (state z 0) (f z) ↔ ∀ i, P i) := by
  obtain ⟨f,m,g⟩ := compiler hc
  refine ⟨fun z => f (state z 0),m.comp candidateMap,?_⟩
  intro z P t
  have cx := stateClosed t.closed 0
  obtain ⟨cl,h⟩ := g _ cx
  refine ⟨cl,?_⟩
  intro good clean dom
  constructor
  · intro works
    apply Classical.byContradiction
    intro no
    obtain ⟨k,j,_,r,e⟩ := dichotomy t no
    obtain ⟨a,b⟩ := cleanExamples n k
    have pair := works _ _ _ _ (clean _ a) (clean _ a) (clean _ a) (clean _ b)
    have yes := (h _ _ a.1 b.1).mpr ((forge e (s:=slots (n+1) (state z 0))
      (by simp [slots])).mpr (by simp [slots,labels]; exact .refl _))
    have solve := (pair (by intro s hs; obtain rfl := List.mem_singleton.mp hs
                            exact iff_of_true (.refl _) yes)).mp (.refl _)
    have eq := (forge e (s:=row (n+1) (state z 0)) (first cx _)).mp (originalRow.mp solve)
    rw [tail (by omega)] at eq
    exact Reuse.appVar rigidLoop (cancel r r eq).2
  · intro all p q u w i j k l same
    have exactBit {p q} (a : good p) (b : good q) :=
      (h _ _ (dom _ a) (dom _ b)).trans (slotsTest (totalStream t all) (dom _ a) (dom _ b))
    exact (exactBit i j).symm.trans ((same _ (by simp)).trans (exactBit k l))

end FrontierResearch.Hierarchy
