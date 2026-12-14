import FrontierResearch.Hierarchy.PointListening

/-! One fixed deed for all common normal consequences of the self-call
law. The packed equation uses just the first and last prefix variables. -/
namespace FrontierResearch.Hierarchy.Rotation
open T Candidate Rows Trace
local infixl:72 " ⬝ " => T.ap

variable {a p q : T} {n : Nat} {c : Env}

theorem selfSolution : Solution reader := ⟨readerClosed,solves⟩

def assignment (n) := taggedRow n reader readerClosed 1

theorem atRow (n p) :
    sub (assignment n).val p = sub (labels 1) (sub (row n reader) p) :=
  (subSub ..).symm

theorem reflect (s : Solution a)
    (hp : Scope (n+1) p) (np : Normal p) (hq : Scope (n+1) q) (nq : Normal q)
    (e : sub (assignment n).val p ≈β sub (assignment n).val q) :
    sub (row n a) p ≈β sub (row n a) q := by
  have h (i) (j : i < n+1) : Entry a (row n reader i) (row n a i) := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j) with b|b
    · subst i; exact .inr ⟨first readerClosed _,first s.closed _⟩
    · exact .inl ⟨_,tail b _,tail b _⟩
  obtain ⟨_,⟨_,_,u,r⟩,l,_⟩ := parse s hp np h
  obtain ⟨_,⟨_,_,v,t⟩,k,_⟩ := parse s hq nq h
  rw [atRow,atRow] at e
  exact r.trans ((displayReflect s.law (labelsTagged 1) u v
    ((l.inst _).symm.trans (e.trans (k.inst _)))).trans t.symm)

theorem common (hp : Scope (n+1) p) (np : Normal p) (hq : Scope (n+1) q) (nq : Normal q) :
    sub (assignment n).val p ≈β sub (assignment n).val q ↔
    ∀ a, Solution a → sub (row n a) p ≈β sub (row n a) q := by
  refine ⟨fun e _ s => reflect s hp np hq nq e,fun h => ?_⟩
  rw [atRow,atRow]
  exact (h _ selfSolution).inst _

def UniversalBit (n : Nat) (c : Env) (d : T) :=
  ∀ p q, Input (n+1) p → Input (n+1) q →
    (Solves (normalized c p) (normalized c q) d ↔
      ∀ a, Solution a → Solves (wrap (n+1) p) (wrap (n+1) q) a)

theorem exactDeed (hc : Markers (n+1) c) :
    ∃ d, Information.CleanDeed d ∧ d ⬝ c n ≈β reader ∧
      Quotient.IdenticalBit (n+1) c reader d ∧ UniversalBit n c d := by
  let r := assignment n
  obtain ⟨l,cl,h⟩ := Observe.decoder hc
  let z := via l (table (n+1) r.val)
  have cz : Closed z := viaScope cl (tableScope r.property)
  obtain ⟨xs,g⟩ := DeedProbe.common hc.closed hc.nf
  let d := DeedProbe.wrapProbe xs z
  have slot : Reads (n+1) c d r.val :=
    fun i hi => (DeedProbe.readingsEq g cz i hi).trans (viaReads h r.val i hi)
  have eq {p q} (j : Input (n+1) p) (k : Input (n+1) q) :
      Solves (normalized c p) (normalized c q) d ↔
      sub (assignment n).val p ≈β sub (assignment n).val q :=
    (Diagram.codes hc j k _).symm.trans (encoded j k slot)
  refine ⟨d,DeedProbe.isDeed cz g.1,?_,fun p q j k => ?_,fun p q j k => ?_⟩
  · have e := slot n (Nat.lt_succ_self _)
    change _ ≈β sub (labels 1) (row n reader n) at e
    rw [first readerClosed,fixed readerClosed] at e
    exact e
  · rw [Probe.originalRow,eq j k]
    exact ⟨fun e => by rw [atRow,atRow]; exact e.inst _,
      reflect selfSolution j.1 j.2.2 k.1 k.2.2⟩
  · simp only [Probe.originalRow,eq j k]
    exact common j.1 j.2.2 k.1 k.2.2

theorem recovers (hc : Markers (n+1) c) : Point Closed (n+1) c reader := by
  obtain ⟨d,g,_,f,_⟩ := exactDeed hc
  intro _ _ _ _ i j u w h
  exact (f _ _ i j).trans ((h d g.1.1).trans (f _ _ u w).symm)

def test (n : Nat) (t : T) :=
  v 0 ⬝ lam (v (n+2) ⬝ (v (n+2) ⬝ v 0 ⬝ ident) ⬝ t)

theorem input (n) : Input (n+2) (test n ident) ∧ Input (n+2) (test n (lam ident)) := by
  simp [Input,test,Neutral,Head,ident]

theorem testEq (c : Closed a) {t} (h : Closed t) (n) :
    sub (row (n+1) a) (test n t) = v 0 ⬝ lam (a ⬝ (a ⬝ v 0 ⬝ ident) ⬝ t) := by
  simp only [test,sub,fixed h,tail (Nat.zero_lt_succ _),ext,first c,fixedRen c]
  rfl

theorem packed (c : Closed a) (n) :
    Solves (wrap (n+2) (test n ident)) (wrap (n+2) (test n (lam ident))) a ↔ Law a := by
  rw [Probe.originalRow,testEq c (t:=ident) (Nat.zero_lt_succ _),
    testEq c (t:=lam ident) (Nat.zero_lt_succ _)]
  constructor
  · intro h x
    have j := (wrap_iff 1 _ _).mp (cancel (rigidVar _) (rigidVar _) h).2
    have k := j.inst (one x)
    simp only [sub,fixed c] at k
    exact k
  · intro h
    exact (Conv.refl _).app (h (v 0)).abs

theorem inclusion (hc : Markers (n+2) c) (ca : Closed a)
    (j : Input (n+2) p) (k : Input (n+2) q)
    (imp : ∀ d, Information.CleanDeed d →
      Solves (normalized c (test n ident)) (normalized c (test n (lam ident))) d →
        Solves (normalized c p) (normalized c q) d)
    (pos : Solves (wrap (n+2) (test n ident)) (wrap (n+2) (test n (lam ident))) a) :
    Solves (wrap (n+2) p) (wrap (n+2) q) a := by
  obtain ⟨d,g,_,_,h⟩ := exactDeed hc
  have premise := (h _ _ (input n).1 (input n).2).mpr fun _ s => (packed s.closed n).mpr s.law
  exact (h _ _ j k).mp (imp d g premise) a ⟨ca,(packed ca n).mp pos⟩

end FrontierResearch.Hierarchy.Rotation
