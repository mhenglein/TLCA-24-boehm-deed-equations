import FrontierResearch.Hierarchy.PointForms

/-! Keeping the first entry β-equal to the candidate is not necessary
for individual recovery. It can lose the bit even on clean inputs
using every slot, when one other row is exact on unrestricted bodies. -/
namespace FrontierResearch.Hierarchy.Quotient
open T Commands Rows Candidate
open Universal (Full spine spineInput spineUses spineRigid countZero countWrap countSpine)
local infixl:72 " ⬝ " => T.ap

def IdenticalBit (m : Nat) (c : Env) (x d : T) :=
  ∀ p q, Input m p → Input m q →
    (Solves (wrap m p) (wrap m q) x ↔ Solves (normalized c p) (normalized c q) d)

theorem exactDeed {s s' n c} (a : Exact All s) (b : Exact Normal s')
    (hc : Markers (n+1) c) :
    ∃ d, Information.CleanDeed d ∧ IdenticalBit (n+1) c (reader s) d ∧
      d ⬝ c n ≈β reader s' := by
  let r := taggedRow n (reader s') (readerClosed _) 1
  obtain ⟨l,cl,h⟩ := Observe.decoder hc
  let z := via l (table (n+1) r.val)
  have cz : Closed z := viaScope cl (tableScope r.property)
  obtain ⟨xs,g⟩ := DeedProbe.common hc.closed hc.nf
  have slot : Reads (n+1) c (DeedProbe.wrapProbe xs z) r.val :=
    fun i hi => (DeedProbe.readingsEq g cz i hi).trans (viaReads h r.val i hi)
  refine ⟨_,DeedProbe.isDeed cz g.1,fun p q j k => ?_,?_⟩
  · exact (coincidence a b j k).trans
      ((encoded j k slot).symm.trans (Diagram.codes hc j k _))
  · have e := slot n (Nat.lt_succ_self _)
    change _ ≈β sub (labels 1) (row n (reader s') n) at e
    rw [first (readerClosed _),fixed (readerClosed _)] at e
    exact e

def test (n : Nat) (t : T) := v (n+1) ⬝ (spine n ⬝ t)

theorem shape {n t} (h : Scope (n+2) t) (j : Normal t) (f : EtaFree t) :
    Full (n+2) (test n t) ∧ EtaFree (wrap (n+2) (test n t)) := by
  have a := spineInput n
  refine ⟨⟨⟨⟨by simp,a.1,h⟩,by simp [test,Head],by simp [Head],trivial,
    a.2.1,a.2.2,j⟩,?_⟩,?_⟩
  · intro i hi
    by_cases k : i ≤ n
    · exact .inr (.inl (spineUses k))
    · exact .inl (show i = n+1 by omega)
  · rw [← countZero,countWrap (t:=test n t) rfl]
    simp [test,countSpine,(countZero _).mpr f]

theorem constantBit {s n c} (a : Exact All s) (hc : Markers (n+2) c)
    {d} (cd : Closed d) (slot : d ⬝ c (n+1) ≈β reader s) :
    Solves (normalized c (test n (v n))) (normalized c (test n ident)) d := by
  let σ (i) := d ⬝ c i
  have u := (shape (t:=v n) (n:=n) (by simp) trivial trivial).1.1
  have w := (shape (t:=ident) (n:=n) (by simp [ident]) trivial (by simp [ident])).1.1
  apply (Universal.deedRow u w hc).mpr
  have cl {t} (h : Scope (n+2) t) : Closed (sub σ t) :=
    scopeSub h (fun i hi => ⟨cd,hc.closed i hi⟩)
  have run (t) : sub σ (test n t) ≈β node s (sub σ (spine n ⬝ t)) :=
    (slot.app (.refl _)).trans (read _ _)
  apply (changeSides (run _) (run _)).mpr
  exact (Conv.refl _).app ((a ..).mpr (.inr
    ⟨memberClosed s (cl u.1.2), memberClosed s (cl w.1.2)⟩))

theorem originalFalse {s} (a : Exact All s) (n) :
    ¬ Solves (wrap (n+2) (test n (v n))) (wrap (n+2) (test n ident)) (reader s) := by
  let σ := row (n+1) (reader s)
  have b : σ n = v n := tail (by omega) _
  have r := spineRigid (show Rigid (σ n) by rw [b]; exact rigidVar _)
  intro solve
  have e := Probe.originalRow.mp solve
  change sub σ (test n (v n)) ≈β sub σ (test n ident) at e
  simp only [test,sub,b,show σ (n+1) = reader s from first (readerClosed _) _,
    show sub σ ident = ident from rfl] at e
  have d := (changeSides (read _ _) (read _ _)).mp e
  rcases (a ..).mp (cancel (rigidTag _) (rigidTag _) d).2 with eq|⟨l,_⟩
  · exact rigidVar n _ (cancel r r eq).2
  · have j := fixedClass l (labels 1)
    rw [sub,sub,subSub] at j
    have tr := spineRigid (s:=fun i => sub (labels 1) (σ i)) (n:=n)
      (by rw [b,sub]; exact rigidTag _)
    exact Reuse.appVar rigidLoop (cancel r tr j).2.symm

/-- Slots are numbered from the inside. Slot n+1 is the first
argument of the original (n+2)-ary input. -/
theorem changeFirst :
    ∃ x y, Closed x ∧ Closed y ∧ ¬ y ≈β x ∧ ∀ n c, Markers (n+2) c →
      Point Closed (n+2) c x ∧
      (∃ d, Information.CleanDeed d ∧ IdenticalBit (n+2) c x d ∧ d ⬝ c (n+1) ≈β y) ∧
      ¬ Point (fun d => Closed d ∧ d ⬝ c (n+1) ≈β x) (n+2) c x ∧
      ∃ p q, Full (n+2) p ∧ Full (n+2) q ∧
        EtaFree (wrap (n+2) p) ∧ EtaFree (wrap (n+2) q) ∧
        ¬ Solves (wrap (n+2) p) (wrap (n+2) q) x ∧
        ∀ d, Closed d → d ⬝ c (n+1) ≈β x →
          Solves (normalized c p) (normalized c q) d ∧ Enc (n+2) c p q d := by
  obtain ⟨s,a⟩ := fullReader
  obtain ⟨s',b⟩ := normalReader
  have different : ¬ reader s' ≈β reader s := by
    intro eq
    obtain ⟨d,h,e,f⟩ := exactDeed a b (selectors 2)
    have j := (shape (n:=0) (t:=v 0) (by simp) trivial trivial).1.1
    have k := (shape (n:=0) (t:=ident) (by simp [ident]) trivial (by simp [ident])).1.1
    exact originalFalse a 0 ((e _ _ j k).mpr (constantBit a (selectors 2) h.1.1 (f.trans eq)))
  refine ⟨_,_,readerClosed s,readerClosed s',different,?_⟩
  intro n c hc
  obtain ⟨d,h,e,f⟩ := exactDeed a b hc
  have j := shape (n:=n) (t:=v n) (by simp) trivial trivial
  have k := shape (n:=n) (t:=ident) (by simp [ident]) trivial (by simp [ident])
  refine ⟨?_,⟨d,h,e,f⟩,?_,_,_,j.1,k.1,j.2,k.2,originalFalse a n,?_⟩
  · intro p q u w hp hq hu hw obs
    exact (e p q hp hq).trans ((obs d h.1.1).trans (e u w hu hw).symm)
  · intro point
    have z := point _ _ _ _ j.1.1 j.1.1 j.1.1 k.1.1 (fun _ hd =>
      iff_of_true (.refl _) (constantBit a hc hd.1 hd.2))
    exact originalFalse a n (z.mp (.refl _))
  · intro z hz r
    have bit := constantBit a hc hz r
    exact ⟨bit,(Diagram.codes hc j.1.1 k.1.1 z).mpr bit⟩

end FrontierResearch.Hierarchy.Quotient
