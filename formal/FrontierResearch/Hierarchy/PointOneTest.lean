import FrontierResearch.Hierarchy.PointFixedRows
import FrontierResearch.Hierarchy.PointCountable
import FrontierResearch.Hierarchy.PointFixed

/-! For every primitive matrix, generate two closed programs. They
agree on all closed arguments exactly on totality. They never agree
at a fresh variable. This step uses no promise at the argument. -/
namespace FrontierResearch.Hierarchy.OneName
open T Plotkin Rows Probe Trace
local infixl:72 " ⬝ " => T.ap

open Program Realizers
open Columns (closedTerm termClosed termCovers Apart)

def trials (z : T) : Nat → T
  | 0 => ident
  | i+1 => z ⬝ num i ⬝ trials z i

def lhs (i : Nat) := loop ⬝ (v 0 ⬝ second) ⬝ trials (v 0 ⬝ konst) (i+1)
def rhsTest (i : Nat) := loop ⬝ closedTerm i ⬝ ident

theorem templatesMap : Maps lhs ∧ Maps rhsTest := by
  have t : Maps closedTerm :=
    (subMaps.comp enumerationMaps).use (litTree ident).const.given.const
  have a : Maps trials := by
    apply natRec (f:=fun z i y => z ⬝ num i ⬝ y) (litTree ident).const
    · exact Maps.lam (Maps.lam
        ((arg.left.left.node (Diagonal.numeral.comp arg.left.right)).node arg.right))
    · intros; rfl
  exact ⟨(litTree _).const.node ((a.comp (litTree _).const).use arg.succ),
    ((litTree _).const.node t).node (litTree _).const⟩

theorem runTrials (z x i) :
    Program.run (trials (v 0 ⬝ konst) i) (pair z x) ≈β trials z i := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    unfold Program.run
    rw [trials,sub,sub,fixed (numClosed _)]
    exact ((firstOf z x).app (.refl _)).app ih

theorem trialsIff {z P} (t : Tests z P) (i) :
    trials z i ≈β ident ↔ ∀ j, j < i → P j := by
  induction i with
  | zero => exact iff_of_true (.refl _) (by intros;omega)
  | succ i ih =>
    by_cases y : P i
    · have e := ((t.yes _ y).app (.refl (trials z i))).trans (identity _)
      rw [trials,changeSides e (Conv.refl ident),ih]
      exact ⟨fun h j g => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ g)).elim
        (fun e => e.symm ▸ y) (h j),fun h j g => h j (by omega)⟩
    · exact iff_of_false (fun e => rigidApp (t.no i y) _ _ e) (fun h => y (h i (by omega)))

theorem oneIndex {z P} (t : Tests z P) (x i) :
    Program.run (lhs i) (pair z x) ≈β Program.run (rhsTest i) (pair z x) ↔
      x ≈β closedTerm i ∧ ∀ j, j ≤ i → P j := by
  have e : Program.run (lhs i) (pair z x) ≈β loop ⬝ x ⬝ trials z (i+1) :=
    ((Conv.refl _).app (secondOf z x)).app (runTrials ..)
  have c : Closed (rhsTest i) := ⟨⟨by simp [loop,delta],termClosed i⟩,DeedProbe.safeI.1⟩
  rw [changeSides e (Conv.refl _),Program.run,fixed c]
  have j : trials z (i+1) ≈β ident ↔ ∀ k, k ≤ i → P k := by
    simpa only [Nat.lt_succ_iff] using trialsIff t (i+1)
  rw [← j]
  constructor
  · intro g
    obtain ⟨l,r⟩ := cancel (rigidApp rigidLoop _) (rigidApp rigidLoop _) g
    exact ⟨(cancel rigidLoop rigidLoop l).2,r⟩
  · exact fun ⟨l,r⟩ => ((Conv.refl _).app l).app r

def seen (P : Nat → Prop) (x : T) :=
  ∃ i, x ≈β closedTerm i ∧ ∀ j, j ≤ i → P j

theorem allSeen (P) : (∀ x, Closed x → seen P x) ↔ ∀ j, P j := by
  constructor
  · intro h j
    have apart : Apart num := ⟨0,fun _ _ _ _ e =>
      numInj (uniqueNF (numNormal _) (numNormal _) e)⟩
    obtain ⟨m,no⟩ := apart.avoids closedTerm j
    obtain ⟨i,e,g⟩ := h _ (numClosed m)
    exact g j (Nat.le_of_not_gt fun a => no m (Nat.le_refl _) i a e)
  · intro h x c
    obtain ⟨i,rfl⟩ := termCovers c
    exact ⟨i,.refl _,fun j _ => h j⟩

theorem neverSeen (P k) : ¬ seen P (v k) := by
  rintro ⟨i,e,_⟩
  have l := e.inst (fun _ => ident)
  rw [fixed (termClosed _)] at l
  exact rigidVar k _ (e.trans l.symm)

def applied (l z) := lam (l ⬝ pair z (v 0))

theorem runApplied {l z} (a : Closed l) (b : Closed z) (x) :
    applied l z ⬝ x ≈β l ⬝ pair z x := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [sub,subPair,fixed a,fixed b]
  exact .refl _

theorem closedApplied {l z} (a : Closed l) (b : Closed z) : Closed (applied l z) := by
  have c := Commands.substituted (σ:=fun _ => ident) (n:=0)
    (fun _ => DeedProbe.safeI.1) (applied l z)
  rw [applied,sub,sub,subPair,fixed a,fixed b] at c
  exact c

theorem wkMap : Maps wk := renMaps.use arg.succ.given.const

theorem appliedMap (l) {z : Env} (h : Maps z) : Maps (fun i => applied l (z i)) :=
  ((litTree l).const.node (((litTree _).const.node (wkMap.comp h)).node (litTree _).const).binder).binder

theorem programs {f : Matrix} (p : Prim f) :
    ∃ u w : Env, Maps u ∧ Maps w ∧ ∀ e, Closed (u e) ∧ Closed (w e) ∧
      (UniversalTest (u e) (w e) ↔ Total f e) ∧ ∀ k, ¬ u e ⬝ v k ≈β w e ⬝ v k := by
  obtain ⟨z,m,t⟩ := toTests p
  obtain ⟨l,r,a,b,g⟩ := Enumerable.templates templatesMap.1 templatesMap.2
  refine ⟨_,_,appliedMap l m,appliedMap r m,?_⟩
  intro e
  have c := (t e).closed
  have eq (x) : applied l (z e) ⬝ x ≈β applied r (z e) ⬝ x ↔
      seen (fun i => ∃ k, f ((e,i),k) = 0) x := by
    rw [changeSides (runApplied a c _) (runApplied b c _),g]
    exact exists_congr (oneIndex (t e) x)
  refine ⟨closedApplied a c,closedApplied b c,?_,fun k h => neverSeen _ k ((eq _).mp h)⟩
  simp only [UniversalTest,eq,allSeen,Total]

end FrontierResearch.Hierarchy.OneName
