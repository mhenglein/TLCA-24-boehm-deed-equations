import FrontierResearch.Hierarchy.PointRestore

/-! Apply the interpretation to the actual substitution in a
normal body. No change of arity or restriction on η-redexes. -/
namespace FrontierResearch.Hierarchy.OpenLaw
open T Trace Candidate Plotkin Rows
local infixl:72 " ⬝ " => T.ap

variable {c : Model} {n d : Nat} {e : Ctx} {p q x y : T} {σ τ ρ : Env}

theorem fromTemplate (s : Scope n p) (g : Normal (sub ρ p))
    (a : ∀ i, i < n → View c e d false (σ i) (τ i) ∧
      (Head (ρ i) → View c e d true (σ i) (τ i))) :
    View c e d false (sub σ p) (sub τ p) ∧
      (Head (sub ρ p) → View c e d true (sub σ p) (sub τ p)) := by
  induction p generalizing n d e σ τ ρ with
  | v i => exact a i s
  | ap _ _ l r =>
    have h := ((l s.1 g.2.1 a).2 g.1).smallApp (r s.2 g.2.2 a).1
    exact ⟨h.gen,fun _ => h⟩
  | lam t ih =>
    refine ⟨.abs ?_,fun h => (h _ rfl).elim⟩
    apply (ih (n:=n+1) (ρ:=ext ρ) s g ?_).1
    intro i hi
    cases i with
    | zero => exact ⟨.name (by simp [Le]),fun _ => .name id⟩
    | succ i =>
      obtain ⟨b,h⟩ := a i (by omega)
      refine ⟨b.rise _,fun k => (h ?_).rise _⟩
      rintro t u
      exact k (ren (up Nat.succ) t) (by simp [ext,u])

theorem fromNormal (s : Scope n p) (g : Normal p)
    (a : ∀ i, i < n → View c e d true (σ i) (τ i)) :
    View c e d false (sub σ p) (sub τ p) :=
  (fromTemplate (ρ:=v) s (by simpa using g)
    (fun i hi => ⟨(a i hi).gen,fun _ => a i hi⟩)).1

def atRow (o : Op) (n) := taggedRow n (reader o) (shut o) 2
def lifted (x : T) (n i : Nat) := if i = n then eta x else v i

theorem onBody (c : Model) (s : Scope (n+1) p) (g : Normal p) :
    View c (fun _ => true) 0 false (sub (atRow c.op n).val p) (sub (lifted c.x n) p) ∧
    sub (lifted c.x n) p ≈β sub (row n c.x) p := by
  constructor
  · apply fromNormal s g
    intro i hi
    change View c _ 0 true (sub (labels 2) (row n (reader c.op) i)) (lifted c.x n i)
    by_cases b : i < n
    · rw [tail b,sub,lifted,if_neg (by omega)]
      exact .atom _
    · rw [show i=n by omega,first (shut _),fixed (shut _),lifted,if_pos rfl]
      exact .reader ..
  · apply subCongr s
    intro i hi
    by_cases b : i < n
    · rw [tail b,lifted,if_neg (by omega)]
      exact .refl _
    · rw [show i=n by omega,first c.closed,lifted,if_pos rfl]
      exact c.abstracted

theorem normalReflection (ok : Realizes c c.op) (a : Scope (n+1) p) (b : Normal p)
    (g : Scope (n+1) q) (j : Normal q)
    (z : sub (atRow c.op n).val p ≈β sub (atRow c.op n).val q) :
    sub (row n c.x) p ≈β sub (row n c.x) q := by
  obtain ⟨l,y⟩ := onBody c a b
  obtain ⟨r,t⟩ := onBody c g j
  exact y.symm.trans ((l.reflect ok r z).trans t)

theorem sound (ok : Realizes c c.op) (n) : Ground.SoundAt c.x (atRow c.op n) :=
  fun _ _ a b => normalReflection ok a.1 a.2.2 b.1 b.2.2

def Reflecting (n : Nat) (m : Env) (x s : T) :=
  ∀ p q, Input (n+1) p → Input (n+1) q →
    Solves (normalized m p) (normalized m q) s → Solves (wrap (n+1) p) (wrap (n+1) q) x

theorem deed {m} (hm : Markers (n+1) m) (ok : Realizes c c.op) :
    ∃ s, Information.CleanDeed s ∧ s ⬝ m n ≈β reader c.op ∧
      Reads (n+1) m s (atRow c.op n).val ∧ Reflecting n m c.x s := by
  let r := atRow c.op n
  obtain ⟨l,cl,h⟩ := Observe.decoder hm
  let z := via l (table (n+1) r.val)
  have cz : Closed z := viaScope cl (tableScope r.property)
  obtain ⟨xs,g⟩ := DeedProbe.common hm.closed hm.nf
  have slot : Reads (n+1) m (DeedProbe.wrapProbe xs z) r.val :=
    fun i hi => (DeedProbe.readingsEq g cz i hi).trans (viaReads h r.val i hi)
  refine ⟨_,DeedProbe.isDeed cz g.1,?_,slot,?_⟩
  · have e := slot n (Nat.lt_succ_self n)
    change _ ≈β sub (labels 2) (row n (reader c.op) n) at e
    rw [first (shut _),fixed (shut _)] at e
    exact e
  · intro p q a b y
    exact Probe.originalRow.mpr (sound ok n p q a b ((encoded a b slot).mp
      ((Diagram.codes hm a b _).mpr y)))

end FrontierResearch.Hierarchy.OpenLaw
