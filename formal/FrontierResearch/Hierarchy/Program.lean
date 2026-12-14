import FrontierResearch.Hierarchy.Failure

/-! Compile a sequence of semidecisions to one closed candidate.
The test receives an ordinary Scott numeral. Its success erases the
argument. Failure leaves a rigid reader. -/
namespace FrontierResearch.Hierarchy
open T Rows Candidate Plotkin Realizers Program Trace
local infixl:72 " ⬝ " => T.ap

structure Tests (z : T) (P : Nat → Prop) : Prop where
  closed : Closed z
  yes : ∀ i, P i → z ⬝ num i ≈β ident
  no : ∀ i, ¬ P i → Rigid (z ⬝ num i)

def inc := lam (wrap 3 (v 0 ⬝ (v 1 ⬝ v 3 ⬝ ident)))
theorem incClosed : Closed inc := by simp [Closed,inc,ident]
theorem incNum (i) : inc ⬝ num i ≈β num (i+1) := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [wrap,sub,ext,one,fixedRen (numClosed _)]
  exact .refl _

def engine (z) :=
  lam (lam (lam (z ⬝ v 1 ⬝ lam (v 3 ⬝ v 3 ⬝ (inc ⬝ v 2)) ⬝ (v 0 ⬝ ident))))
def call (z t) := engine z ⬝ engine z ⬝ t
def state (z i) := call z (num i)
def gate (z i) := z ⬝ num i ⬝ lam (call z (inc ⬝ num i))

theorem engineClosed {z} (h : Closed z) : Closed (engine z) := by
  simp [Closed,engine,bigger h 3,ident,bigger incClosed 4]

theorem callClosed {z t} (h : Closed z) (l : Closed t) : Closed (call z t) :=
  ⟨⟨engineClosed h,engineClosed h⟩,l⟩

theorem stateClosed {z} (h : Closed z) (i) : Closed (state z i) :=
  callClosed h (numClosed i)

theorem gateClosed {z} (h : Closed z) (i) : Closed (gate z i) :=
  ⟨⟨h,numClosed _⟩,bigger (callClosed (t:=inc ⬝ num i) h ⟨incClosed,numClosed i⟩) 1⟩

theorem unfoldState {z} (h : Closed z) (i) :
    state z i ≈β reader (gate z i) := by
  let b := lam (z ⬝ v 1 ⬝ lam (v 3 ⬝ v 3 ⬝ (inc ⬝ v 2)) ⬝ (v 0 ⬝ ident))
  have e := full 2 b (push (num i) (one (engine z)))
  simp only [b,sub,fixed h,fixed incClosed,fill,push,one,ext,
    fixedRen (numClosed i),fixedRen (engineClosed h)] at e
  unfold reader wk
  rw [fixedRen (gateClosed h i)]
  exact e

theorem advance {z P} (t : Tests z P) {i} (y : P i) :
    state z i ≈β lam (state z (i+1)) := by
  refine (unfoldState t.closed i).trans ?_
  unfold reader wk
  rw [fixedRen (gateClosed t.closed _)]
  apply Conv.abs
  have a := ((t.yes i y).app (.refl (lam (call z (inc ⬝ num i))))).trans (identity _)
  apply Conv.trans (a.app (.refl _))
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [fixed (callClosed (t:=inc ⬝ num i) t.closed ⟨incClosed,numClosed i⟩)]
  exact (Conv.refl _).app (incNum i)

theorem before {z P} (t : Tests z P) (k) (h : ∀ i, i < k → P i) :
    pad (state z 0) k ≈β state z k := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    have l := (ih (fun i hi => h i (by omega))).trans (advance t (h k (by omega)))
    apply Conv.trans (l.app (.refl _))
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed (stateClosed t.closed _)]
    exact .refl _

theorem dichotomy {z P} (t : Tests z P) (e : ¬ ∀ i, P i) :
    ∃ k j, Closed j ∧ Rigid j ∧ pad (state z 0) k ≈β reader j := by
  have least (m) (a : ¬ P m) : ∃ k, (∀ i, i < k → P i) ∧ ¬ P k := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases h : ∀ i, i < m → P i
      · exact ⟨m,h,a⟩
      obtain ⟨i,b⟩ := Classical.not_forall.mp h
      exact ih i (Classical.byContradiction fun f => b (fun j => (f j).elim))
        (fun g => b (fun _ => g))
  obtain ⟨m,b⟩ := Classical.not_forall.mp e
  obtain ⟨k,h,a⟩ := least m b
  exact ⟨k,gate z k,gateClosed t.closed k,rigidApp (t.no k a) _,
    (before t k h).trans (unfoldState t.closed k)⟩

theorem totalStream {z P} (t : Tests z P) (a : ∀ i, P i) : Stream (state z) :=
  ⟨stateClosed t.closed,fun i => advance t (a i)⟩

theorem pointIff {n c z P} (hc : Markers (n+2) c) (t : Tests z P) :
    Point Closed (n+2) c (state z 0) ↔ ∀ i, P i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨k,j,cl,r,e⟩ := dichotomy t no
    exact pointFailure hc (stateClosed t.closed _) cl r e h
  · intro all p q u w a b g h eq
    have d := totalStream t all
    exact (oneRow d a b).trans (((rows hc a b g h).mp eq _).trans (oneRow d g h).symm)

theorem candidateMap : Maps (fun z => state z 0) := by
  have en : Maps engine :=
    (((arg.node (litTree _).const).node (litTree _).const).node (litTree _).const).binder.binder.binder
  exact (en.node en).node (litTree _).const

end FrontierResearch.Hierarchy
