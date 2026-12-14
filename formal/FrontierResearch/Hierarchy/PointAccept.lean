import FrontierResearch.Hierarchy.PointReflect
import FrontierResearch.Hierarchy.PointCover

/-! Exact recovery at the guarded program, including the version
with a dummy leading binder. -/
namespace FrontierResearch.Hierarchy.Diagonal
open T Rows Candidate
open FrontierResearch.Hierarchy.Quotient (IdenticalBit)
local infixl:72 " ⬝ " => T.ap

variable {n : Nat} {c σ : Env} {p q x : T}

def Entry (t : T) := (∃ i, t = v i) ∨ Closed t ∧ Live t

theorem parse (s : Scope n p) (a : Normal p) (h : ∀ i, i < n → Entry (σ i)) :
    ∃ t, Fits t ∧ sub σ p ≈β t ∧ (Head p → Live t) := by
  induction p generalizing n σ with
  | v i =>
    have l : Live (σ i) := by
      rcases h _ s with ⟨j,e⟩|⟨_,e⟩
      · rw [e]; exact .atom (nameFits j) (by simp [Head])
      · exact e
    exact ⟨_,l.fits,.refl _,fun _ => l⟩
  | ap f b left right =>
    obtain ⟨_,_,e,l⟩ := left s.1 a.2.1 h
    obtain ⟨_,d,g,_⟩ := right s.2 a.2.2 h
    obtain ⟨_,k,j⟩ := (l a.1).apply d
    exact ⟨_,k.fits,(e.app g).trans j,fun _ => k⟩
  | lam p ih =>
    have up (i) (j : i < n+1) : Entry (ext σ i) := by
      cases i with
      | zero => exact .inl ⟨0,rfl⟩
      | succ i =>
        rcases h i (by omega) with ⟨k,e⟩|⟨cl,l⟩
        · rw [ext,e]; exact .inl ⟨_,rfl⟩
        · rw [ext,fixedRen cl]; exact .inr ⟨cl,l⟩
    obtain ⟨_,d,g,_⟩ := ih s a up
    exact ⟨_,d.abs,g.abs,fun j => (j _ rfl).elim⟩

theorem rowIff (cx : Closed x) (lx : Live x) (u : Input (n+1) p) (v : Input (n+1) q) :
    Solves (wrap (n+1) p) (wrap (n+1) q) x ↔
      sub (taggedRow n x cx 1).val p ≈β sub (taggedRow n x cx 1).val q := by
  have h (i) (j : i < n+1) : Entry (row n x i) := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j) with e|e
    · subst i; rw [first cx]; exact .inr ⟨cx,lx⟩
    · rw [tail e]; exact .inl ⟨_,rfl⟩
  rw [Probe.originalRow]
  have eq (t) : sub (taggedRow n x cx 1).val t = sub (labels 1) (sub (row n x) t) :=
    (subSub ..).symm
  rw [eq,eq]
  refine ⟨fun e => e.inst _,fun e => ?_⟩
  obtain ⟨_,⟨_,a⟩,l,_⟩ := parse u.1 u.2.2 h
  obtain ⟨_,⟨_,b⟩,r,_⟩ := parse v.1 v.2.2 h
  exact l.trans ((displayReflect (labelsTagged 1) a b
    ((l.inst _).symm.trans (e.trans (r.inst _)))).trans r.symm)

theorem exactDeed (cx : Closed x) (lx : Live x) (hc : Markers (n+1) c) :
    ∃ d, Information.CleanDeed d ∧ IdenticalBit (n+1) c x d ∧ d ⬝ c n ≈β x := by
  let r := taggedRow n x cx 1
  obtain ⟨l,cl,h⟩ := Observe.decoder hc
  let z := via l (table (n+1) r.val)
  have cz : Closed z := viaScope cl (tableScope r.property)
  obtain ⟨xs,g⟩ := DeedProbe.common hc.closed hc.nf
  have slot : Reads (n+1) c (DeedProbe.wrapProbe xs z) r.val :=
    fun i hi => (DeedProbe.readingsEq g cz i hi).trans (viaReads h r.val i hi)
  refine ⟨_,DeedProbe.isDeed cz g.1,fun p q j k => ?_,?_⟩
  · exact (rowIff cx lx j k).trans ((encoded j k slot).symm.trans (Diagram.codes hc j k _))
  · have e := slot n (Nat.lt_succ_self _)
    change _ ≈β sub (labels 1) (row n x n) at e
    rw [first cx,fixed cx] at e
    exact e

theorem recovers (cx : Closed x) (lx : Live x) (hc : Markers (n+1) c) :
    Point Closed (n+1) c x := by
  obtain ⟨d,g,f,_⟩ := exactDeed cx lx hc
  intro _ _ _ _ i j u w h
  exact (f _ _ i j).trans ((h d g.1.1).trans (f _ _ u w).symm)

end FrontierResearch.Hierarchy.Diagonal
