import FrontierResearch.Samples
import FrontierResearch.ProbeLimits

/-! Move the two quantifiers in the finite profile theorem. Only the
existence of a dispatcher for one explicit listing remains to be proved. -/
namespace FrontierResearch.Commands
open T Diagram Observe Plotkin

/-- Extend a finite table with I beyond its domain. -/
def padRow (m : Nat) (a : Env) : Env := fun i => if i < m then a i else ident

theorem rowBound (m) (a : Env) : ∃ n, ∀ i, Scope n (padRow m a i) := by
  induction m with
  | zero => exact ⟨0,fun i => by simp [padRow,ident]⟩
  | succ m ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨k,j⟩ := finiteScope (a m)
    refine ⟨n+k,fun i => ?_⟩
    by_cases hi : i = m
    · subst i
      rw [padRow,if_pos (Nat.lt_succ_self _)]
      exact widen j (by omega)
    · have e : padRow (m+1) a i = padRow m a i := by
        simp only [padRow,show i < m+1 ↔ i < m by omega]
      rw [e]
      exact widen (h i) (by omega)

theorem padSame {m p} (h : Scope m p) (a : Env) : sub (padRow m a) p = sub a p :=
  agree h (fun _ hi => if_pos hi)

def Dispatchers (l : Listing) :=
  ∀ m a n, (∀ i, Scope n (padRow m a i)) → ∃ s, Works s n (padRow m a) l

/-- One closed assignment for all clean bodies over these parameters,
even when the given assignment contains free variables. -/
theorem allBodies {l} (program : Dispatchers l) (m) (a : Env) :
    ∃ u : Env, (∀ i, Closed (u i)) ∧
      ∀ p q, CleanBody m p → CleanBody m q → (sub u p ≈β sub u q ↔ sub a p ≈β sub a q) := by
  obtain ⟨n,cl⟩ := rowBound m a
  obtain ⟨s,r⟩ := program m a n cl
  refine ⟨assignment s n (padRow m a),fun i => stateClosed s ((scopeWrap ..).mpr (cl i)),?_⟩
  intro p q hp hq
  rw [transfer r cl hp.1.2 hp.2 hq.1.2 hq.2,padSame hp.1.1,padSame hq.1.1]

theorem oneTest {l} (program : Dispatchers l) {n c} (hc : Markers (n+1) c) (x : T) :
    ∃ s, Closed s ∧ ∀ p q, CleanBody (n+1) p → CleanBody (n+1) q →
      (Solves (normalized c p) (normalized c q) s ↔
        Solves (wrap (n+1) p) (wrap (n+1) q) x) := by
  obtain ⟨a,cl,ok⟩ := allBodies program (n+1) (row n x)
  obtain ⟨d,hd,read⟩ := decoder hc
  refine ⟨via d (table (n+1) a),viaScope hd (tableScope (fun i _ => cl i)),?_⟩
  intro p q hp hq
  exact (codes hc hp.1 hq.1 _).symm.trans ((Rows.encoded hp.1 hq.1 (viaReads read a)).trans
    ((ok p q hp hq).trans Probe.originalRow.symm))

end FrontierResearch.Commands
