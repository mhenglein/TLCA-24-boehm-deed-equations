import FrontierResearch.Hierarchy.PointGround

/-! A unary reader admitting nontrivial identifications only between
terms with closed representatives is recoverable. Each proof of a
positive equality needs only a finite list of node equations. -/
namespace FrontierResearch.Hierarchy.Ground
open T Commands Rows Trace Candidate
open Hierarchy.Quotient (Form Good Fits value node readerClosed Exact rigidTag
  decompose fitsScope fixedClass hasClosed taggedId rigid read subNode Linked exactKernel)
local infixl:72 " ⬝ " => T.ap

variable {s : Alphabet} {a b : Env} {p q : Form} {σ : Env} {k : Nat}

def Grounded (t) := ∃ y, Closed y ∧ t ≈β y

def ClosedEdges (s : Alphabet) := ∀ t u, H s 0 t ≈β H s 0 u →
    t ≈β u ∨ Grounded t ∧ Grounded u

theorem closedClass {P} (e : Exact P s) : ClosedEdges s := by
  intro t u h
  exact ((e ..).mp h).imp_right (fun j => ⟨hasClosed j.1,hasClosed j.2⟩)

theorem closedEdges (r : Rules s a b) (ca : ∀ i, Closed (a i))
    (cb : ∀ i, Closed (b i)) : ClosedEdges s := by
  have move {x y} (j : x ≈β y) : Grounded x → Grounded y := by
    rintro ⟨u,c,e⟩
    exact ⟨u,c,j.symm.trans e⟩
  intro t u h
  replace h := (exactKernel r ..).mp h
  induction h with
  | beta e => exact .inl e
  | edge i => exact .inr ⟨⟨_,ca i,.refl _⟩,⟨_,cb i,.refl _⟩⟩
  | symm _ ih =>
    rcases ih with g|⟨j,k⟩
    · exact .inl g.symm
    · exact .inr ⟨k,j⟩
  | trans _ _ l m =>
    rcases l with g|⟨j,k⟩ <;> rcases m with f|⟨w,z⟩
    · exact .inl (g.trans f)
    · exact .inr ⟨move g.symm w,z⟩
    · exact .inr ⟨j,move f k⟩
    · exact .inr ⟨j,z⟩

theorem groundedFixed {p} (h : Grounded p) (σ) : p ≈β sub σ p := by
  obtain ⟨_,c,e⟩ := h
  have j := e.inst σ
  rw [fixed c] at j
  exact e.trans j.symm

theorem support (e : ClosedEdges s) (t : Tagged 1 σ) (same : ∀ i, σ i = v i → i < k)
    (g : Good p) (h : value s p ≈β sub σ (value s p)) : Fits k p := by
  induction g generalizing k σ with
  | atom i =>
    obtain ⟨_,_,_,l,r⟩ := h
    exact same i ((frozenVar t r).symm.trans (frozenVar taggedId l))
  | box j ih =>
    rw [value,subNode] at h
    have d := (cancel (rigidTag _) (rigidTag _) h).2
    rcases e _ _ d with l|⟨a,_⟩
    · exact ih t same l
    · exact ih t same (groundedFixed a _)
  | app a g _ l r =>
    have u := rigid s taggedId g a
    rw [subId] at u
    have d := cancel u (rigid s t g a) h
    exact ⟨l t same d.1,r t same d.2⟩
  | abs j ih =>
    apply ih t.lift _ ((wrap_iff 1 _ _).mp h)
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i =>
      have d := congrArg (sub (one ident)) hi
      simp [ext,subRen,one] at d
      exact Nat.succ_lt_succ (same i d)

theorem closedFits (e : ClosedEdges s) (g : Good p) (h : Grounded (value s p)) : Fits 0 p :=
  support e (labelsTagged 1) (by simp [labels,tag]) g (groundedFixed h _)

def Demand (s : Alphabet) (p q : Form) :=
  ∃ l : List (Entry (Quotient.reader s)), ∀ t, Satisfies t l → value t p ≈β value t q

theorem nodeDemand (a : Good p) (b : Good q) (c : Fits 0 p) (d : Fits 0 q)
    (e : value s (.box p) ≈β value s (.box q)) : Demand s (.box p) (.box q) := by
  have j := (changeSides (readMeaning s (.box p)) (readMeaning s (.box q))).mpr e
  let r : Entry (Quotient.reader s) := ⟨p,q,⟨a,b⟩,j⟩
  refine ⟨[r],?_⟩
  intro t h
  have y : Keeps t p q := h r (by simp)
  rw [Keeps,taggedValue,taggedValue,fixed (fitsScope t c),fixed (fitsScope t d)] at y
  exact y

theorem demands (f : ClosedEdges s) (a : Good p) (b : Good q)
    (e : value s p ≈β value s q) : Demand s p q := by
  induction a generalizing q with
  | atom i =>
    have u := e.inst v
    cases decompose taggedId (.atom i) b u
    exact ⟨[],fun _ _ => .refl _⟩
  | box a ih =>
    have u := e.inst v
    cases decompose taggedId (.box a) b u with
    | box d =>
      cases b with
      | box b =>
        rw [subId,subId] at d
        rcases f _ _ d with h|⟨j,k⟩
        · obtain ⟨l,r⟩ := ih b h
          refine ⟨l,fun t g => (Conv.refl (tag 0)).app ?_⟩
          exact (((Conv.refl _).app (r t g)).app (.refl _)).app (.refl _)
        · exact nodeDemand a b (closedFits f a j) (closedFits f b k) e
  | abs a ih =>
    cases decompose taggedId (.abs a) b (e.inst v) with
    | abs =>
      cases b with
      | abs b =>
        obtain ⟨l,r⟩ := ih b ((wrap_iff 1 _ _).mp e)
        exact ⟨l,fun t g => (r t g).abs⟩
  | app i a m l r =>
    cases decompose taggedId (.app i a m) b (e.inst v) with
    | app x y =>
      cases b with
      | app _ b n =>
        simp only [subId] at x y
        obtain ⟨u,j⟩ := l b x
        obtain ⟨w,k⟩ := r n y
        exact ⟨u++w,fun t h =>
          (j t (fun z e => h z (List.mem_append_left _ e))).app
            (k t (fun z e => h z (List.mem_append_right _ e)))⟩

theorem witness {n p q} (f : ClosedEdges s) (a : Input (n+1) p) (b : Input (n+1) q)
    (e : sub (row n (Quotient.reader s)) p ≈β sub (row n (Quotient.reader s)) q) :
    ∃ t, SoundAt (Quotient.reader s) (rowAt n t) ∧ sub (rowAt n t).val p ≈β sub (rowAt n t).val q := by
  obtain ⟨_,l,h⟩ := Quotient.parseRow a
  obtain ⟨_,r,j⟩ := Quotient.parseRow b
  obtain ⟨ls,m⟩ := demands f l r ((changeSides (h s) (j s)).mp e)
  obtain ⟨t,v,z⟩ := finite (readerClosed s) ls
  exact ⟨_,sound (lambdaReader s) v n,(changeSides (atRow (h t)) (atRow (j t))).mpr
    ((m t z).inst (labels 1))⟩

theorem point {n c} (hc : Markers (n+1) c) (f : ClosedEdges s) :
    Point Closed (n+1) c (Quotient.reader s) := by
  intro p q u w a b j k obs
  have g := (rows hc a b j k).mp obs
  rw [Probe.originalRow,Probe.originalRow]
  constructor
  · intro e
    obtain ⟨t,h,y⟩ := witness f a b e
    exact h u w j k ((g (rowAt n t)).mp y)
  · intro e
    obtain ⟨t,h,y⟩ := witness f j k e
    exact h p q a b ((g (rowAt n t)).mpr y)

/-- The uniform variant only needs one effective enumeration of
the positive equations on the finite syntax of forms. -/
theorem oneDeed {n c} (hc : Markers (n+1) c) (f : ClosedEdges s)
    (l : ListOf (Quotient.reader s)) (all : ∀ e : Entry (Quotient.reader s), ∃ i, l.l i = e.l ∧ l.r i = e.r) :
    ∃ d, Information.CleanDeed d ∧ Quotient.IdenticalBit (n+1) c (Quotient.reader s) d := by
  obtain ⟨t,v,y⟩ := model (readerClosed s) l
  have every (ls : List (Entry (Quotient.reader s))) : Satisfies t ls := by
    intro e _
    obtain ⟨i,a,b⟩ := all e
    rw [← a,← b]
    exact y i
  let r := rowAt n t
  obtain ⟨l,cl,h⟩ := Observe.decoder hc
  let z := via l (table (n+1) r.val)
  have cz : Closed z := viaScope cl (tableScope r.property)
  obtain ⟨xs,g⟩ := DeedProbe.common hc.closed hc.nf
  have slot : Reads (n+1) c (DeedProbe.wrapProbe xs z) r.val :=
    fun i hi => (DeedProbe.readingsEq g cz i hi).trans (viaReads h r.val i hi)
  refine ⟨_,DeedProbe.isDeed cz g.1,fun p q j k => ?_⟩
  rw [Probe.originalRow,← Diagram.codes hc j k _,encoded j k slot]
  refine ⟨?_,sound (lambdaReader s) v n _ _ j k⟩
  intro eq
  obtain ⟨_,p',a⟩ := Quotient.parseRow j
  obtain ⟨_,q',b⟩ := Quotient.parseRow k
  obtain ⟨ls,m⟩ := demands f p' q' ((changeSides (a s) (b s)).mp eq)
  exact (changeSides (atRow (a t)) (atRow (b t))).mpr ((m t (every ls)).inst (labels 1))

end FrontierResearch.Hierarchy.Ground
