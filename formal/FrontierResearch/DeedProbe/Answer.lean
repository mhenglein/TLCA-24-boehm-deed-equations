import FrontierResearch.DeedProbe.Pair
import FrontierResearch.DeedProbe.Reset

/-! Issue 68. Deeds can replace all closed probes at the fixed
markers. The finite-member assertion fails even for η-free deeds. -/
namespace FrontierResearch.DeedProbe
open T Diagram Probe FiniteMember
local infixl:72 " ⬝ " => T.ap

/-- The argument list depends only on the markers. No separation
hypothesis or normalization of the closed program is required. -/
theorem simulation {m} {c : Env} (cl : ∀ i, i < m → Closed (c i))
    (nf : ∀ i, i < m → Normal (c i)) :
    ∃ xs, ∀ s, Closed s → Deed (wrapProbe xs s) ∧ EtaFree (wrapProbe xs s) ∧
      Reads m c (wrapProbe xs s) (readings s c) := by
  obtain ⟨xs,g⟩ := common cl nf
  exact ⟨xs,fun _ h => ⟨(isDeed h g.1).1,(isDeed h g.1).2,readingsEq g h⟩⟩

theorem twoDeeds {n c} (hc : Markers (n+2) c) : Witnesses n c := by
  obtain ⟨_,g⟩ := common hc.closed hc.nf
  exact pairFrom hc g

/-- Each member must satisfy the syntactic deed condition before
any applications. Both sufficiency tests allow arbitrary readout. -/
def HasDeedMember (good : T → Prop) (m : Nat) (c : Env) :=
  ∀ ss : List T, (∀ s ∈ ss, Deed s) → Sufficient good m c ident ss →
    ∃ s ∈ ss, Sufficient good m c ident [s]

theorem refute {good m c s t} (h : PairOnly good m c s t) (a : Deed s) (b : Deed t) :
    ¬ HasDeedMember good m c := by
  intro all
  obtain ⟨u,hu,g⟩ := all [s,t] (by simp [a,b]) h.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact h.2.1 g
  · exact h.2.2 g

theorem answer {n c} (hc : Markers (n+2) c) :
    ¬ HasDeedMember (CleanBody (n+2)) (n+2) c ∧
    ¬ HasDeedMember (CleanInput (n+2)) (n+2) c := by
  obtain ⟨_,_,a,_,b,_,_,_,_,p,q⟩ := twoDeeds hc
  exact ⟨refute p a b,refute q a b⟩

/-- Mixed prefix lengths and widths. The second term has an η-redex. -/
theorem mixed :
    let c : Env := fun i => if i = 0 then lam (v 0 ⬝ v 0 ⬝ v 0) else lam (lam (v 1 ⬝ v 0))
    Resets 2 c (args 3) := by
  intro c
  refine ⟨fun _ => safeArgs,fun i _ => ?_⟩
  unfold c
  split <;> apply reset <;> simp [Head,Closed]

/-- No single deed simulates the constant-Ω program on every closed
βη-normal argument. An eraser of exactly the required length detects it. -/
theorem noUniformDeed : Closed (lam loop) ∧
    ¬ ∃ d, Deed d ∧ ∀ t, Probe.Safe t → d ⬝ t ≈β lam loop ⬝ t := by
  have cl : Closed loop := by simp [Closed,loop,delta]
  refine ⟨Plotkin.bigger cl 1,?_⟩
  rintro ⟨d,⟨cd,p,rfl,np⟩,h⟩
  obtain ⟨i,xs,hi,_,e⟩ := spine (m:=1) (p:=p) ⟨cd,np⟩
  obtain rfl : i = 0 := by omega
  let t := wrap xs.length ident
  have yes : lam p ⬝ t ≈β ident := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [e,stackMap,sub,one]
    exact discard (n:=xs.length) (k:=0) _ (by simp) (by simp)
  have no : lam loop ⬝ t ≈β loop := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed cl]
    exact .refl _
  exact Rows.rigidLoop _ (no.symm.trans ((h t (safeConst _)).symm.trans yes))

end FrontierResearch.DeedProbe
