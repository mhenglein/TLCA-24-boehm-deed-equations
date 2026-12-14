import FrontierResearch.Hierarchy.Bounds
import FrontierResearch.Certificate.Solutions

/-! The premise in point recovery can encode totality even when the
original solutions of each equation are fixed throughout the reduction.
This concerns one comparison, not the complexity of quantifying over all
comparisons for the same candidate. -/
namespace FrontierResearch.Hierarchy.Comparison
open T Plotkin Rows Probe Period Realizers Program Diagonal
local infixl:72 " ⬝ " => T.ap

def reset := lam (lam ident)
def program (z h) := lam (z ⬝ (v 0 ⬝ inc ⬝ num 0) ⬝ h)
def select (z h j) := z ⬝ num j ⬝ h

def machine (a t) := a ⬝ reset ⬝ DeedProbe.delay t ⬝ ident ⬝ numberPart a
def left (n t) := Universal.spine n ⬝ source (v (n+1)) ⬝ (machine (v (n+1)) t ⬝ v n)
def right (n t b) := Universal.spine n ⬝ target (v (n+1)) ⬝ (machine (v (n+1)) t ⬝ b)

theorem shapes {t} (ct : Closed t) (n) :
    Input (n+2) (left n t) ∧ Input (n+2) (right n t (v n)) ∧
      Input (n+2) (right n t (eta (v n))) := by
  obtain ⟨a,b,c,d⟩ := tagInputs n
  obtain ⟨e,g,_⟩ := DeedProbe.delaySafe ct
  have l := bigger e (n+2)
  have k := Universal.spineInput n
  simp [Input,Neutral,Head,left,right,machine,reset,numberPart,second,ident,eta,Trace.wk,
    a,b,c,d,l,g,k.1,k.2.2]
  exact k.2.1

open Universal (SingleExpansion etaCount countWrap countZero countSpine Full Occurs spineUses)

theorem single {t} (ct : Closed t) (n) :
    SingleExpansion (n+2) (left n t) (right n t (v n)) (right n t (eta (v n))) := by
  have m : etaCount (machine (v (n+1)) t) = 0 := by
    have d := (countZero (DeedProbe.delay t)).mpr (DeedProbe.delaySafe ct).2.2
    simp only [machine,etaCount,d]
    rfl
  have l : etaCount (source (v (n+1))) = 0 := rfl
  have r : etaCount (target (v (n+1))) = 0 := rfl
  unfold SingleExpansion
  rw [countWrap (by rfl),countWrap (by rfl),countWrap (by rfl)]
  simp [left,right,l,r,countSpine,m]

theorem allSlots {t} (ct : Closed t) (n) :
    Full (n+2) (left n t) ∧ Full (n+2) (right n t (v n)) ∧
      Full (n+2) (right n t (eta (v n))) := by
  have uses (u b : T) (i) (hi : i < n+2) :
      Occurs i (Universal.spine n ⬝ u ⬝ (machine (v (n+1)) t ⬝ b)) := by
    by_cases e : i ≤ n
    · exact .inl (.inl (spineUses e))
    · exact .inr (.inl (.inr (.inl (show i = n+1 by omega))))
  obtain ⟨a,b,d⟩ := shapes ct n
  exact ⟨⟨a,uses _ _⟩,⟨b,uses _ _⟩,d,uses _ _⟩

theorem closedProgram {z h} (cz : Closed z) (ch : Closed h) : Closed (program z h) :=
  ⟨⟨bigger cz 1,⟨Nat.zero_lt_succ _,bigger incClosed 1⟩,bigger (numClosed 0) 1⟩,bigger ch 1⟩

theorem atChurch {z h} (cz : Closed z) (ch : Closed h) (j) :
    program z h ⬝ Church.numeral j ≈β select z h j := by
  have count (i) : Church.times inc (num 0) i ≈β num i := by
    induction i with
    | zero => exact .refl _
    | succ i ih => exact ((Conv.refl inc).app ih).trans (incNum i)
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,fixed cz,fixed ch,fixed incClosed,fixed (numClosed 0),one]
  exact ((Conv.refl z).app ((Church.run ..).trans (count j))).app (.refl _)

theorem runMachine {s : Env} {a z h j} (cz : Closed z) (ch : Closed h)
    (e : sub s a ≈β candidate j) :
    sub s (machine a (program z h)) ≈β select z h j := by
  have ct := closedProgram cz ch
  have drop : candidate j ⬝ reset ≈β ident := by
    unfold candidate pair
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    simp only [sub,Trace.dropWk,one]
    exact full 2 ident (push (Church.numeral j) (one (rotor (j+2))))
  have d := (e.app (.refl reset)).trans drop
  have u : sub s a ⬝ second ≈β Church.numeral j := (e.app (.refl _)).trans (secondOf ..)
  simp only [machine,numberPart,sub,fixed (DeedProbe.delaySafe ct).1,fixedJ,
    fixed (show Closed reset by simp [Closed,reset,ident]),fixed DeedProbe.safeI.1]
  have w := (((d.app (.refl (DeedProbe.delay _))).trans (identity _)).app
    (.refl ident)).trans (DeedProbe.force ct)
  exact (w.app u).trans (atChurch cz ch j)

/-- At a rigid second slot the first guard forces an actual indexed
candidate even if the supplied first slot has no known normal form. -/
theorem atRigid {n z h} {s : Env} (cz : Closed z) (ch : Closed h)
    (ca : Closed (s (n+1))) (r : Rigid (s n)) (b : T) :
    sub s (left n (program z h)) ≈β sub s (right n (program z h) b) ↔
      ∃ j, s (n+1) ≈β candidate j ∧
        select z h j ⬝ s n ≈β select z h j ⬝ sub s b := by
  let a := s (n+1)
  let u := machine (v (n+1)) (program z h)
  have read {j} (e : a ≈β candidate j) :
      sub s u ⬝ s n ≈β sub s u ⬝ sub s b ↔
        select z h j ⬝ s n ≈β select z h j ⬝ sub s b := by
    have l := runMachine (s:=s) (a:=v (n+1)) cz ch e
    exact changeSides (l.app (.refl _)) (l.app (.refl _))
  have head := Universal.spineRigid r
  simp only [left,right,sub,subSource,subTarget]
  constructor
  · intro eq
    obtain ⟨l,g⟩ := cancel (rigidApp head _) (rigidApp head _) eq
    obtain ⟨i,d,t⟩ := (tags ca).mp (cancel head head l).2
    obtain ⟨j,f⟩ := numeralOfTests (shutPart ca) d t
    have e := i.trans (build (shutPart ca) f)
    exact ⟨j,e,(read e).mp g⟩
  · rintro ⟨j,e,g⟩
    have tag : source a ≈β target a := by
      have conv {p} (hp : Scope 2 p) :
          sub (one a) p ≈β sub (one (candidate j)) p := by
        apply subCongr hp
        intro i _
        cases i
        · exact e
        · exact .refl _
      have l := conv (p:=source (v 0)) (by simp [source,numberPart,triple,Trace.wk,up,second,ident])
      have k := conv (p:=target (v 0)) (by
        simp [target,numberPart,triple,Trace.wk,up,second,ident,recordOf,pair,wheel,copy])
      rw [subSource,subSource] at l
      rw [subTarget,subTarget] at k
      exact l.trans ((genuineTags j).trans k.symm)
    exact ((Conv.refl _).app tag).app ((read e).mpr g)

structure Witness (h : T) : Prop where
  shut : Closed h
  same : ∀ b, Closed b → h ⬝ b ≈β h ⬝ eta b
  apart : ¬ h ⬝ v 0 ≈β h ⬝ eta (v 0)

theorem selectAt {z P} (t : Tests z P) (h) {j} (yes : P j) : select z h j ≈β h :=
  ((t.yes j yes).app (.refl h)).trans (identity _)

theorem separates {z h P} (t : Tests z P) (w : Witness h) (i j) :
    ¬ select z h j ⬝ v i ≈β select z h j ⬝ eta (v i) := by
  intro e
  by_cases y : P j
  · have f := selectAt t h y
    have l := ((changeSides (f.app (.refl _)) (f.app (.refl _))).mp e).inst (fun _ => v 0)
    simp only [sub,subEta,fixed w.shut] at l
    exact w.apart l
  · have r := rigidApp (t.no j y) h
    exact rigidVar i _ (cancel r r e).2

/-- Original sets are independent of the search outcomes. -/
theorem originals {z h P} (t : Tests z P) (w : Witness h) (n) {x} (cx : Closed x) :
    let a := program z h
    (Solves (wrap (n+2) (left n a)) (wrap (n+2) (right n a (v n))) x ↔
      ∃ j, x ≈β candidate j) ∧
    ¬ Solves (wrap (n+2) (left n a)) (wrap (n+2) (right n a (eta (v n)))) x := by
  have ca : Closed (row (n+1) x (n+1)) := by rw [first cx]; exact cx
  have b : row (n+1) x n = v n := tail (Nat.lt_succ_self n) _
  have r : Rigid (row (n+1) x n) := b.symm ▸ rigidVar n
  simp only [originalRow,atRigid t.closed w.shut ca r,subEta,sub,first cx,b]
  exact ⟨⟨fun ⟨j,l,_⟩ => ⟨j,l⟩,fun ⟨j,l⟩ => ⟨j,l,.refl _⟩⟩,
    fun ⟨j,_,e⟩ => separates t w n j e⟩

theorem sameRows {z h P} (t : Tests z P) (w : Witness h) (n) :
    let a := program z h
    Candidate.Same (n+2) (left n a) (right n a (v n))
      (left n a) (right n a (eta (v n))) ↔ ∀ i, P i := by
  intro a
  constructor
  · intro all j
    apply Classical.byContradiction
    intro bad
    let s : Env := fun i => if i = n+1 then candidate j else loop
    have cs (i) (_ : i < n+2) : Closed (s i) := by
      unfold s
      split
      · exact candidateClosed _
      · simp [Closed,loop,delta]
    have ca : s (n+1) = candidate j := if_pos rfl
    have cb : s n = loop := if_neg (by omega)
    have r : Rigid (s n) := cb.symm ▸ rigidLoop
    have read := atRigid (n:=n) t.closed w.shut (cs (n+1) (by omega)) r
    have e := (all ⟨s,cs⟩).mp ((read (v n)).mpr ⟨j,by rw [ca];exact .refl _,.refl _⟩)
    have head := Universal.spineRigid r
    have l := (cancel (rigidApp head _) (rigidApp head _) (show
        sub s (Universal.spine n) ⬝ sub s (source (v (n+1))) ⬝ (sub s (machine (v (n+1)) a) ⬝ s n) ≈β
        sub s (Universal.spine n) ⬝ sub s (target (v (n+1))) ⬝ (sub s (machine (v (n+1)) a) ⬝ sub s (eta (v n)))
        from e)).2
    have f := runMachine (s:=s) (a:=v (n+1)) t.closed w.shut (j:=j)
      (by rw [sub,ca];exact .refl _)
    have g := (changeSides (f.app (.refl _)) (f.app (.refl _))).mp l
    have d := rigidApp (t.no j bad) h
    have y := (cancel d d g).2
    rw [subEta] at y
    exact r _ y
  · intro all s
    by_cases l : ∃ u, s.val n ≈β lam u
    · obtain ⟨u,e⟩ := l
      have j := ((etaCongr e).trans (etaLam u)).trans e.symm
      simp only [right,sub,subEta]
      exact changeSides (.refl _) ((Conv.refl _).app ((Conv.refl _).app j.symm))
    · have r : Rigid (s.val n) := fun _ e => l ⟨_,e⟩
      have read := atRigid (n:=n) t.closed w.shut (s.property (n+1) (by omega)) r
      rw [read,read,subEta,sub]
      apply exists_congr
      intro j
      have f := selectAt t h (all j)
      exact and_congr Iff.rfl (iff_of_true (.refl _)
        ((changeSides (f.app (.refl _)) (f.app (.refl _))).mpr
          (w.same _ (s.property n (by omega)))))

theorem bodyMaps (n h) {z : Nat → T} (m : Maps z) :
    Maps (fun e => left n (program (z e) h)) ∧
    ∀ b, Maps (fun e => right n (program (z e) h) b) := by
  have prog : Maps (fun e => program (z e) h) :=
    ((m.node (litTree _).const).node (litTree _).const).binder
  have delayMap : Maps DeedProbe.delay := (guardCompiler.use (litNat 0).const).binder
  have code : Maps (fun e => machine (v (n+1)) (program (z e) h)) :=
    (((litTree _).const.node (delayMap.comp prog)).node (litTree _).const).node (litTree _).const
  exact ⟨(litTree _).const.node (code.node (litTree _).const),
    fun _ => (litTree _).const.node (code.node (litTree _).const)⟩

def Agree (D : T → Prop) (c : Env) (p q r : T) :=
  ∀ s, D s → (Solves (normalized c p) (normalized c q) s ↔
    Solves (normalized c p) (normalized c r) s)

theorem raw {m c p q r} (hc : Markers m c)
    (hp : Input m p) (hq : Input m q) (hr : Input m r) :
    (∀ s, Closed s → (Enc m c p q s ↔ Enc m c p r s)) ↔ Agree Closed c p q r := by
  simp only [Agree,Diagram.codes hc hp hq,Diagram.codes hc hp hr]

theorem reverse {n z h P} (t : Tests z P) (ch : Closed h) {c} (hc : Markers (n+2) c) :
    let a := program z h
    EncodedInclusion c (left n a) (right n a (eta (v n))) (left n a) (right n a (v n)) := by
  intro a
  obtain ⟨i,j,k⟩ := shapes (closedProgram t.closed ch) n
  apply (relation hc i k i j).mpr
  intro s cs e
  by_cases l : ∃ u, s n ≈β lam u
  · obtain ⟨u,d⟩ := l
    have eq := ((etaCongr d).trans (etaLam u)).trans d.symm
    have move : sub s (right n a (eta (v n))) ≈β sub s (right n a (v n)) := by
      simp only [right,sub,subEta]
      exact (Conv.refl _).app ((Conv.refl _).app eq)
    exact e.trans move
  · have r : Rigid (s n) := fun _ y => l ⟨_,y⟩
    have read := atRigid (n:=n) t.closed ch (cs (n+1) (by omega)) r
    obtain ⟨b,g,_⟩ := (read _).mp e
    exact (read _).mpr ⟨b,g,.refl _⟩

theorem premiseBound (c p q r) :
    Agree Closed c p q r ↔ ∀ s, Closed s → ∀ j, ∃ k,
      valid (normalized c p ⬝ s) (normalized c q ⬝ s)
        (normalized c p ⬝ s) (normalized c r ⬝ s) j k := by
  simp only [Agree,Solves,← validIff,Semi.sameIff]

/-- The compiler is independent of the markers. At each exact length
the original discrepancy includes the fixed closed term candidate 0. -/
theorem reduction (n) {f : Matrix} (p : Prim f) :
    ∃ l q r : Nat → T, Maps l ∧ Maps q ∧ Maps r ∧ ∀ e,
      Full (n+2) (l e) ∧ Full (n+2) (q e) ∧ Full (n+2) (r e) ∧
      SingleExpansion (n+2) (l e) (q e) (r e) ∧
      (∀ x, Closed x →
        (Solves (wrap (n+2) (l e)) (wrap (n+2) (q e)) x ↔ ∃ j, x ≈β candidate j) ∧
        ¬ Solves (wrap (n+2) (l e)) (wrap (n+2) (r e)) x) ∧
      ∀ c, Markers (n+2) c →
        EncodedInclusion c (l e) (r e) (l e) (q e) ∧
        (EncodedInclusion c (l e) (q e) (l e) (r e) ↔ Total f e) ∧
        (Agree Closed c (l e) (q e) (r e) ↔ Total f e) ∧
        (Agree Information.CleanDeed c (l e) (q e) (r e) ↔ Total f e) ∧
        ((∀ s, Closed s → (Enc (n+2) c (l e) (q e) s ↔
          Enc (n+2) c (l e) (r e) s)) ↔ Total f e) := by
  obtain ⟨_,_,_,hs,hn,hb,all⟩ := Programs.enumeration
  obtain ⟨h,ch,same,bad⟩ := Plotkin.witness hs hn hb all
  have w : Witness h := ⟨ch,same,bad⟩
  obtain ⟨z,m,t⟩ := toTests p
  obtain ⟨a,b⟩ := bodyMaps n h m
  refine ⟨_,_,_,a,b (v n),b (eta (v n)),?_⟩
  intro e
  have ct := closedProgram (t e).closed ch
  obtain ⟨i,j,k⟩ := allSlots ct n
  refine ⟨i,j,k,single ct n,fun x cx => originals (t e) w n cx,?_⟩
  intro c hc
  have back := reverse (t e) ch hc
  have eq := (Candidate.rows hc i.1 j.1 i.1 k.1).trans (sameRows (t e) w n)
  refine ⟨back,?_,eq,(Information.sameViews hc hc i.1 j.1 i.1 k.1 Iff).trans eq,
    (raw hc i.1 j.1 k.1).trans eq⟩
  exact ⟨fun h => eq.mp (fun s cs => ⟨h s cs,back s cs⟩),
    fun h s cs => (eq.mpr h s cs).mp⟩

end FrontierResearch.Hierarchy.Comparison
