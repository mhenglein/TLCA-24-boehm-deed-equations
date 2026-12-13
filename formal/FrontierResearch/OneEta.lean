import FrontierResearch.Compiler

/-! A computable count of syntactic eta redexes. Equality in the calculus stays beta. -/
namespace FrontierResearch.Universal
open T Plotkin Trace
local infixl:72 " ⬝ " => T.ap

/-- Test whether the operator avoids slot zero by weakening it back after substitution. -/
def rootEta : T → Nat
  | ap f (v 0) => if wk (sub (one ident) f) = f then 1 else 0
  | _ => 0

@[simp] def etaCount : T → Nat
  | v _ => 0
  | ap f t => etaCount f + etaCount t
  | lam b => etaCount b + rootEta b

theorem rootZero (b) : rootEta b = 0 ↔ ∀ f, b ≠ wk f ⬝ v 0 := by
  constructor
  · rintro z f rfl
    simp [rootEta,dropWk] at z
  · intro free
    match b with
    | ap f (v 0) =>
      have no : wk (sub (one ident) f) ≠ f := fun e =>
        free (sub (one ident) f) (by rw [e])
      simp [rootEta,no]
    | ap _ (v (_+1)) | ap _ (ap ..) | ap _ (lam _) | v _ | lam _ => rfl

/-- The count agrees with the independent recursive predicate used for recovery. -/
theorem countZero (t) : etaCount t = 0 ↔ EtaFree t := by
  induction t <;> simp_all [Nat.add_eq_zero_iff,rootZero,wk]

theorem countWrap {t} (h : rootEta t = 0) (n) : etaCount (wrap n t) = etaCount t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wrap,etaCount,ih]
    cases n <;> simp [rootEta] at h ⊢ <;> assumption

/-- Every compiled application ends in an application. This blocks eta
even for arbitrary source programs under an arbitrary number of binders. -/
@[simp] theorem countCompile (i t) : etaCount (compile (driver (v i)) t) = 0 := by
  induction t generalizing i with
  | v => rfl
  | ap f a l r =>
    simp only [compile,etaCount,l,r]
    rfl
  | lam t ih =>
    have shift : wk (driver (v i)) = driver (v (i+1)) := rfl
    rw [compile,etaCount,shift,ih]
    cases t <;> rfl

@[simp] theorem countCall (i t x) : etaCount (call (v i) t x) = etaCount x := by
  have z : etaCount (driver (v i)) = 0 := rfl
  simp [call,z]

/-- The only redex in the final field is the deliberately inserted expansion. -/
@[simp] theorem countExpansion (i) : etaCount (eta (v i)) = 1 := by
  change 0 + (if wk (sub (one ident) (wk (v i))) = wk (v i) then 1 else 0) = 1
  rw [dropWk,if_pos rfl]

/-- Counts in the stripped bodies and in the actual source inputs. -/
def SingleExpansion (m : Nat) (p q r : T) : Prop :=
  etaCount p = 0 ∧ etaCount q = 0 ∧ etaCount r = 1 ∧
  etaCount (wrap m p) = 0 ∧ etaCount (wrap m q) = 0 ∧ etaCount (wrap m r) = 1

/-- A source with a redex below a binder would defeat a guard on the operator alone. -/
theorem nestedControl :
    let t := lam (lam (v 1 ⬝ v 0))
    etaCount t = 1 ∧ etaCount (compile (driver (v 0)) t) = 0 := by decide

end FrontierResearch.Universal
