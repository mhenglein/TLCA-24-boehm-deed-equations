import FrontierResearch.Dispatch

/-! A single closed test works before the equation is chosen. -/
namespace FrontierResearch.Probe
open T Diagram
local infixl:72 " ⬝ " => T.ap

/-- Uniform closure of an arbitrary finite open assignment. -/
theorem uniformRow (m) (a : Env) :
    ∃ u : Env, (∀ i, Closed (u i)) ∧ ∀ p q, CleanBody m p → CleanBody m q →
      (sub u p ≈β sub u q ↔ sub a p ≈β sub a q) :=
  Commands.allBodies Program.implemented m a

def Exact (m : Nat) (c : Env) (x s : T) :=
  ∀ p q, CleanBody m p → CleanBody m q →
    (Solves (normalized c p) (normalized c q) s ↔ Solves (wrap m p) (wrap m q) x)

/-- Choose one probe after the candidate but before *all* input pairs.
The equation at the probe needs no further readout. -/
theorem singleton {n c} (hc : Markers (n+1) c) (x : T) :
    ∃ s, Closed s ∧ Exact (n+1) c x s :=
  Commands.oneTest Program.implemented hc x

theorem rawSingleton {n c} (hc : Markers (n+1) c) (x : T) :
    ∃ s, Closed s ∧ ∀ p q, CleanBody (n+1) p → CleanBody (n+1) q →
      (Rows.Enc (n+1) c p q s ↔ Solves (wrap (n+1) p) (wrap (n+1) q) x) := by
  obtain ⟨s,cl,ok⟩ := singleton hc x
  exact ⟨s,cl,fun p q u w => (codes hc u.1 w.1 s).trans (ok p q u w)⟩

theorem Exact.sufficient {m c x s} (h : Exact m c x s) :
    Sufficient (CleanBody m) m c x [s] :=
  fun p q u w a b d e obs =>
    (h p q a b).symm.trans ((obs s (by simp)).trans (h u w d e))

theorem restrict {m c x ss} (h : Sufficient (CleanBody m) m c x ss) :
    Sufficient (CleanInput m) m c x ss :=
  fun p q u w a b d e => h p q u w a.body b.body d.body e.body

theorem necessaryBody {n c ss} (hc : Markers (n+2) c) (cl : ∀ s ∈ ss, Closed s)
    (g : Sufficient (CleanBody (n+2)) (n+2) c ident ss) :
    ∃ s ∈ ss, ¬ (s ⬝ c (n+1) ≈β ident) ∧
      InfiniteOrder (s ⬝ c n) ∧ ¬ Absorbs (s ⬝ c n) :=
  necessary hc cl (restrict g)

/-- The restrictions of the lower bound hold on every exact test at I. -/
theorem forced {n c s} (hc : Markers (n+2) c) (cl : Closed s)
    (h : Exact (n+2) c ident s) :
    ¬ s ⬝ c (n+1) ≈β ident ∧ InfiniteOrder (s ⬝ c n) ∧ ¬ Absorbs (s ⬝ c n) := by
  obtain ⟨u,mem,g⟩ := necessaryBody hc (by simpa using cl) h.sufficient
  exact (List.mem_singleton.mp mem) ▸ g

theorem binary {c} (hc : Markers 2 c) :
    ∃ s, Closed s ∧ Exact 2 c ident s ∧ ¬ s ⬝ c 1 ≈β ident ∧
      InfiniteOrder (s ⬝ c 0) ∧ ¬ Absorbs (s ⬝ c 0) := by
  obtain ⟨s,cl,g⟩ := singleton hc ident
  exact ⟨s,cl,g,forced hc cl g⟩

theorem controls (n : Nat) (x) :
    CleanInput (n+2) (v 0) ∧ CleanInput (n+2) (v 0 ⬝ v 0) ∧
    Solves (wrap (n+2) (v 0)) (wrap (n+2) (v 0)) x ∧
    ¬ Solves (wrap (n+2) (v 0)) (wrap (n+2) (v 0 ⬝ v 0)) x := by
  have add {p} (e : EtaFree (lam p)) (k) : EtaFree (wrap (k+1) p) := by
    induction k with
    | zero => exact e
    | succ k h => exact ⟨h,by intro f; simp⟩
  have hi : EtaFree (lam (v 0 ⬝ v 0)) :=
    (Observe.etaAbs _).mpr ⟨⟨trivial,trivial⟩,fun _ g => (ap.inj g).1 ▸
      (show Universal.Occurs 0 (v 0) from rfl)⟩
  refine ⟨⟨by simp [Input,Neutral,Head],add (by simp) _⟩,
    ⟨by simp [Input,Neutral,Head],add hi _⟩,.refl _,?_⟩
  rw [originalRow,sub,sub,sub,tail (n:=n+1) (by omega)]
  intro bad
  have eq := uniqueNF (p:=v 0) (q:=v 0 ⬝ v 0) trivial (by simp [Head]) bad
  contradiction

/-- In every arity at least two, even an arbitrary function on answer
vectors needs at least one bit, already on fully eta-free inputs. -/
theorem minimal (n c x) : ¬ Sufficient (CleanInput (n+2)) (n+2) c x [] := by
  obtain ⟨p,q,yes,no⟩ := controls n x
  intro h
  exact no ((h _ _ _ _ p p p q (by simp)).mp yes)

end FrontierResearch.Probe
