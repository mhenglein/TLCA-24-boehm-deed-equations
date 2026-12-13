import FrontierResearch.Singleton

/-! The three necessary conditions on the readings of a singleton do
not characterize sufficient probes, even on fully eta-free inputs. -/
namespace FrontierResearch.Probe
open T Rows Diagram
local infixl:72 " ⬝ " => T.ap

/-- All entries of a constant table agree. The first and last
projections distinguish that table from the original row at I. -/
theorem constantFails {n c s b} (hc : Markers (n+2) c)
    (r : Reads (n+2) c s (fun _ => b)) :
    ¬ Sufficient (CleanInput (n+2)) (n+2) c ident [s] := by
  have p : CleanInput (n+2) (v (n+1)) :=
    ⟨Arities.firstInput _,Arities.firstEtaFree _⟩
  have q := (controls n ident).1
  have yes := (codes hc p.1 q.1 s).mp ((encoded p.1 q.1 r).mpr (.refl _))
  intro h
  have bad := (h _ _ _ _ p p p q (by
    intro t mem
    obtain rfl := List.mem_singleton.mp mem
    exact iff_of_true (.refl _) yes)).mp (.refl _)
  rw [originalRow,sub,sub,first (by simp [Closed,ident]),tail (by omega)] at bad
  exact rigidVar 0 _ bad.symm

/-- The second reading of an exact probe supplies an inhabited
counterexample for every arity at least two. -/
theorem conditionsInsufficient {n c} (hc : Markers (n+2) c) :
    ∃ s, Closed s ∧ ¬ s ⬝ c (n+1) ≈β ident ∧
      InfiniteOrder (s ⬝ c n) ∧ ¬ Absorbs (s ⬝ c n) ∧
      ¬ Sufficient (CleanInput (n+2)) (n+2) c ident [s] := by
  obtain ⟨u,cl,ok⟩ := singleton hc ident
  obtain ⟨_,inf,live⟩ := forced hc cl ok
  let b := u ⬝ c n
  have closed : Closed b := ⟨cl,hc.closed n (by omega)⟩
  have read (i) : lam b ⬝ c i ≈β b := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed closed]
    exact .refl _
  refine ⟨lam b,Plotkin.bigger closed 1,?_,?_,?_,constantFails hc (fun i _ => read i)⟩
  · intro h
    obtain ⟨p,e⟩ := inf 2
    have eq : lam (v 0) ≈β lam (lam p) := h.symm.trans ((read _).trans e)
    exact rigidVar 0 _ ((wrap_iff 1 _ _).mp eq)
  · intro d
    obtain ⟨p,e⟩ := inf d
    exact ⟨p,(read _).trans e⟩
  · intro h
    exact live fun x => ((read n).symm.app (.refl x)).trans ((h x).trans (read n))

end FrontierResearch.Probe
