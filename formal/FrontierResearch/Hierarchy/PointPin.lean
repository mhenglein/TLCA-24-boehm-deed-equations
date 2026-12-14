import FrontierResearch.Hierarchy.PointColour
import FrontierResearch.Hierarchy.PointLaws

/-! Pinning the first reading by one normal identity. Either that
reading is the original X up to β or it accepts every abstraction
at every datum. Combine this with the two delayed comparisons. -/
namespace FrontierResearch.Hierarchy.Coupled
open T Rows Plotkin Trace Candidate Layer
local infixl:72 " ⬝ " => T.ap

def branch (h) := lam (v 1 ⬝ v 0 ⬝ (v 0 ⬝ h ⬝ v 0))
def arg (a) := v 0 ⬝ ident ⬝ a
def pinL (h) := lam (query (v 1) (branch h) (arg (v 1)) (arg (v 1)))
def pinR (h) := lam (query (v 1) (branch h) (arg (v 1)) (eta (arg (v 1))))
def Broad (a) := ∀ k p, Accept a (eta k) p
def Law (a) := ∀ k p, k ⬝ ident ≈β p → Accept a k p
def OnAbstractions (a) := ∀ k p, eta k ≈β k → k ⬝ ident ≈β p → Accept a k p

theorem Law.restrict {a} (h : Law a) : OnAbstractions a := fun k p _ => h k p

theorem pinData {h} (ch : Closed h) (nh : Normal h) :
    Data 1 (pinL h) ∧ Data 1 (pinR h) := by
  simp [pinL,pinR,query,Data,branch,arg,eta,wk,ident,up,Head,bigger ch 3,nh]

theorem pinAt {h a} (ch : Closed h) (ca : Closed a) :
    Holds (pinL h) (pinR h) a ↔ Accept a (branch h) (arg a) := by
  unfold Holds atName pinL pinR Accept
  simp only [query,branch,arg,sub,subEta,fixed ch,fixed DeedProbe.safeI.1,ext,fixedRen ca]
  exact wrap_iff 1 _ _

theorem readBranch (d : Colour.References) :
    Colour.Read d 0 (branch (over 2 d.h)) (eta (v 0)) :=
  .abs (.funMark (.name (by decide)) (.refl _))

theorem readArg (d : Colour.References) :
    Colour.Read d 0 (arg (over 1 d.a)) (v 1) :=
  .argMark (.refl _) (.refl _)

theorem readEta (d : Colour.References) :
    Colour.Read d 0 (eta (arg (over 1 d.a))) (eta (v 1)) := by
  have r := (readArg d).rename (f:=Nat.succ) (higherSucc 0) (by intro; omega)
  exact .abs (.app r (.name (by decide)))

theorem splitAt (d : Colour.References) {x} (cx : Closed x)
    (e : Accept x (branch (over 2 d.h)) (arg (over 1 d.a))) :
    Broad x := by
  have s := ((Colour.Read.plain (d:=d) cx).app (readBranch d)).app (readArg d)
  have f := (s.app (readArg d)).reflect (s.app (readEta d)) e
  intro k p
  have u := f.inst (push k (one p))
  simp only [sub,subEta,fixed cx] at u
  exact u

theorem splitReading (d : Colour.Data) (e : Accept d.a (branch d.h) (arg d.a)) :
    Broad d.a := by
  apply splitAt d.refs d.ca
  simpa only [Colour.Data.refs,overClosed d.ch,overClosed d.ca] using e

theorem branchEval {h x} (ch : Closed h) (e : h ⬝ ident ≈β x) :
    branch h ⬝ ident ≈β arg x := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,one,fixed ch]
  exact (Conv.refl _).app (((identity h).app (.refl _)).trans e)

theorem pinTrue {h x} (ch : Closed h) (cx : Closed x) (e : h ⬝ ident ≈β x) (j : Law x) :
    Holds (pinL h) (pinR h) x :=
  (pinAt ch cx).mpr (j _ _ (branchEval ch e))

theorem sameFirst {a x} (e : a ≈β x) (k p) : Accept a k p ↔ Accept x k p := by
  have f := (e.app (.refl k)).app (.refl p)
  exact changeSides (f.app (.refl _)) (f.app (.refl _))

theorem pinOnAbstractions {h x a} (ch : Closed h) (ca : Closed a)
    (e : h ⬝ ident ≈β x) (j : OnAbstractions x) :
    Holds (pinL h) (pinR h) a ↔ a ≈β x ∨ Broad a := by
  rw [pinAt ch ca]
  constructor
  · intro f
    by_cases l : a ≈β x
    · exact .inl l
    · exact .inr (splitReading ⟨h,a,ch,ca,fun z => l (z.symm.trans e)⟩ f)
  · rintro (g|g)
    · apply (sameFirst g _ _).mpr
      apply j _ _ (etaLam _)
      exact (branchEval ch e).trans ((Conv.refl _).app g.symm)
    · let u := v 1 ⬝ v 0 ⬝ (v 0 ⬝ h ⬝ v 0)
      have r := ((Conv.refl a).app (etaLam u)).app (Conv.refl (arg a))
      exact (changeSides (r.app (.refl _)) (r.app (.refl _))).mp (g _ _)

theorem pinIff {h x a} (ch : Closed h) (ca : Closed a) (e : h ⬝ ident ≈β x) (j : Law x) :
    Holds (pinL h) (pinR h) a ↔ a ≈β x ∨ Broad a :=
  pinOnAbstractions ch ca e j.restrict

/-- A finite normal guard for the class consisting of x and the
readings admitting all comparisons with an actual abstraction. -/
theorem specifyOnAbstractions {x} (cx : Closed x) (j : OnAbstractions x) :
    ∃ g l, Data 1 g ∧ Data 1 l ∧ ∀ a, Closed a → (Holds g l a ↔ a ≈β x ∨ Broad a) := by
  obtain ⟨ch,nh,_⟩ := DeedProbe.delaySafe cx
  obtain ⟨fg,fl⟩ := pinData ch nh
  exact ⟨_,_,fg,fl,fun _ ca => pinOnAbstractions ch ca (DeedProbe.force cx) j⟩

theorem specify {x} (cx : Closed x) (j : Law x) :
    ∃ g l, Data 1 g ∧ Data 1 l ∧ ∀ a, Closed a → (Holds g l a ↔ a ≈β x ∨ Broad a) :=
  specifyOnAbstractions cx j.restrict

theorem broadByValue {a} (j : Broad a) : ByValue a := by
  intro k l p _ _ _ f g _
  have ok {t} (e : eta t ≈β t) : Accept a t p := by
    have r := ((Conv.refl a).app e).app (Conv.refl p)
    exact (changeSides (r.app (.refl _)) (r.app (.refl _))).mp (j _ _)
  exact iff_of_true (ok f) (ok g)

theorem lawful : Law subject :=
  fun k p e => (keyTest k p).mpr (.inr e)

theorem pinFailure {c} (hc : Markers 2 c) : ¬ Point Closed 2 c subject := by
  obtain ⟨g,j,fg,fj,guard⟩ := specify closed lawful
  apply exclude hc fg fj ((guard subject closed).mpr (.inl (.refl _))) (fun _ h => h)
  intro z cz _ h
  rcases (guard (z ⬝ c 1) ⟨cz,hc.closed 1 (by decide)⟩).mp h with e|e
  · intro k l p ck cl cp f g eq
    rw [sameFirst e,sameFirst e]
    exact byValue k l p ck cl cp f g eq
  · exact broadByValue e

/-- Unrestricted β-normal inputs, all closed probes and any common
arity above one. The exact coupled comparison does not suffice. -/
theorem failure {n c} (hc : Markers (n+2) c) :
    ¬ Point Closed (n+2) c subject :=
  fun j => pinFailure (selectors 2) ((Arity.allArities hc (selectors 2) closed).mp j)

end FrontierResearch.Hierarchy.Coupled
