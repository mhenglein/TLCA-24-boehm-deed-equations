import FrontierResearch.Hierarchy.PointOnePrograms

/-! Reduction from totality with a fixed premise in each positive
arity. The common-left version has a varying premise. -/
namespace FrontierResearch.Hierarchy.OneName
open T Plotkin Rows Probe Trace
local infixl:72 " ⬝ " => T.ap

open Program

def family (n : Nat) (h : Env) :=
  Maps (fun e => source n (h e)) ∧ Maps (fun e => target n (h e)) ∧
    Maps (fun e => first n (h e)) ∧ Maps (fun e => secondSide n (h e)) ∧
    Maps (fun e => third n (h e))

theorem produce {h : Env} (m : Maps h) (n) : family n h := by
  have hide {g : Env} (l : Maps g) : Maps (fun e => ignore (g e)) := (wkMap.comp l).binder
  have delayMap : Maps DeedProbe.delay := (Diagonal.guardCompiler.use (litNat 0).const).binder
  have k : Maps (fun e => code (v n) (slot n) (h e)) :=
    ((((litTree _).const.node (hide (delayMap.comp m))).node (litTree _).const).node
      (litTree _).const).node (litTree _).const
  have j : Maps (fun e => accept (slot n) (code (v n) (slot n) (h e))) :=
    ((litTree _).const.node ((wkMap.comp k).node (litTree _).const)).binder
  have q : Maps (fun e => query (v n) (slot n) (h e)) := (litTree _).const.node (hide j)
  have bodies (x y) : Maps (fun e => x ⬝ (query (v n) (slot n) (h e) ⬝ y)) :=
    (litTree _).const.node (q.node (litTree _).const)
  exact ⟨bodies _ _,bodies _ _,bodies _ _,bodies _ _,bodies _ _⟩

/-- The same represented family works with every admissible marker
list. The names prem, clean and expanded depend on n alone. -/
theorem reduction {f : Matrix} (p : Prim f) :
    ∃ h : Env, Maps h ∧ ∀ n, family n h ∧ ∀ e,
      Form n 0 (prem n) ∧ Form n 0 (clean n) ∧ Form n 1 (expanded n) ∧
      Form n 0 (source n (h e)) ∧ Form n 1 (target n (h e)) ∧
      Form n 0 (first n (h e)) ∧ Form n 0 (secondSide n (h e)) ∧
      Form n 1 (third n (h e)) ∧
      ∀ c, Markers (n+1) c → Comparisons n c (h e) (Total f e) := by
  obtain ⟨u,w,mu,mw,k⟩ := programs p
  have m : Maps (fun i => test (u i) (w i)) := ((litTree _).const.node mu).node mw
  refine ⟨_,m,fun n => ⟨produce m n,?_⟩⟩
  intro e
  obtain ⟨a,b,g,_⟩ := k e
  obtain ⟨i,j,r,s,t,x,y,z⟩ := promises (closedTest a b) n
  refine ⟨i,j,r,s,t,x,y,z,fun c hc => ?_⟩
  rw [← g]
  exact encoded a b hc

end FrontierResearch.Hierarchy.OneName
