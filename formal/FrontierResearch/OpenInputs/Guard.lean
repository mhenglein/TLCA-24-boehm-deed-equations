import FrontierResearch.Inverse
import FrontierResearch.OpenInputs.Relative
import FrontierResearch.Universal

/-! A fixed free head can enforce a closed controller. All comparisons
are beta conversions. Use raw codes so indices beyond the prefix stay free. -/
namespace FrontierResearch.OpenInputs
open T Rows Plotkin Universal
local infixl:72 " ⬝ " => T.ap

/-- Scope has room for the prefix and k fixed parameters. -/
def Clean (k m : Nat) (p : T) := Input (m+k) p ∧ EtaFree (wrap m p)

theorem freezeClean (i t) : etaCount (freeze i t) = 0 := by
  unfold freeze
  induction t generalizing i with
  | v => rfl
  | ap f a l r => simp [compile,l,r]
  | lam t ih =>
    change etaCount (lam (compile (v (i+1)) t)) = 0
    rw [etaCount,ih]
    cases t <;> rfl

/-- Strip n+2 binders. The first two slots are x,y. The fixed parameter
a has index n+2. The body is a z (x (freeze x h) y). -/
def guardBody (n : Nat) (z h : T) :=
  v (n+2) ⬝ z ⬝ useAt n h (v n)

theorem cleanGuard {k n z h} (hz : Scope (n+2+max 1 k) z) (nz : Normal z)
    (ez : etaCount z = 0) (hh : Scope k h) :
    Clean (max 1 k) (n+2) (guardBody n z (ren (·+(n+2)) h)) := by
  have bound : Scope (n+2+max 1 k) (ren (·+(n+2)) h) :=
    scopeRen hh (fun _ _ => by omega)
  obtain ⟨a,b⟩ := frozen (d:=n+1) bound (by omega)
  refine ⟨by simp [Input,Neutral,Head,guardBody,useAt,hz,nz,a,b] <;> omega,?_⟩
  apply (countZero _).mp
  rw [countWrap (t:=guardBody n z (ren (·+(n+2)) h)) (by rfl)]
  simp [guardBody,useAt,ez,freezeClean]

/-- This is the precise point where changing a would invalidate cancellation. -/
theorem guardIff {s : Env} {n} (ra : Rigid (s (n+2))) (h g) :
    sub s (guardBody n (v (n+1)) h) ≈β sub s (guardBody n ident g) ↔
      s (n+1) ≈β ident ∧ Solves (sub s h) (sub s g) (s n) := by
  have run (e : s (n+1) ≈β ident) (t) :
      sub s (useAt n t (v n)) ≈β sub s t ⬝ s n :=
    ((e.app (thaw e t)).trans (identity _)).app (.refl _)
  constructor
  · intro j
    have e : s (n+1) ≈β ident := forces ra j
    exact ⟨e,(changeSides (run e h) (run e g)).mp (cancel (rigidApp ra (s (n+1))) (rigidApp ra ident) j).2⟩
  · rintro ⟨e,j⟩
    exact ((Conv.refl _).app e).app ((changeSides (run e h) (run e g)).mpr j)

/-- After applying the first argument, parameters start above n fresh slots. -/
theorem rowAbove (n j x) : row n x (j+(n+1)) = v (j+n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (ren Nat.succ) ih

/-- Retraction for the context under the tail binders. Send the second
slot to a name outside scope k, keeping the original names distinct. -/
def unshift (n k : Nat) : Env :=
  fun i => if i = n then v k else v (i-(n+1))

theorem recoverProgram (n k x t) :
    sub (unshift n k) (sub (row (n+1) x) (ren (·+(n+2)) t)) = t := by
  rw [subRen,subSub]
  have e : (fun i => sub (unshift n k) (row (n+1) x (i+(n+2)))) = v := by
    funext i
    rw [rowAbove,sub,unshift,if_neg (by omega),Nat.add_sub_cancel]
  rw [e,subId]

/-- For k=0 one fixed parameter defeats all closed probes. For k>0 the
same obstruction defeats even all probes over those k parameters.
Only slot two must be in scope. The originals are [I] and the empty set. -/
theorem guardedLoss (n k : Nat) :
    ∃ p q r, Clean (max 1 k) (n+2) p ∧ Clean (max 1 k) (n+2) q ∧
      Clean (max 1 k) (n+2) r ∧
      (∀ (c : Env) s, Scope k (s ⬝ c n) →
        (Enc (n+2) c p q s ↔ s ⬝ c (n+1) ≈β ident) ∧
        (Enc (n+2) c p r s ↔ s ⬝ c (n+1) ≈β ident)) ∧
      (∀ x, Closed x →
        (Solves (wrap (n+2) p) (wrap (n+2) q) x ↔ x ≈β ident) ∧
        ¬ Solves (wrap (n+2) p) (wrap (n+2) r) x) := by
  obtain ⟨h,g,hh,hg,ok,bad⟩ := relativePrograms k
  let lift := ren (·+(n+2))
  let p := guardBody n (v (n+1)) (lift h)
  let q := guardBody n ident (lift h)
  let r := guardBody n ident (lift g)
  have right {t} (ht : Scope k t) : Clean (max 1 k) (n+2) (guardBody n ident (lift t)) :=
    cleanGuard (by simp [ident]) trivial rfl ht
  refine ⟨p,q,r,cleanGuard (by simp <;> omega) trivial rfl hh,right hh,right hg,?_,?_⟩
  · intro c s cs
    let a := fun i => s ⬝ c i
    let b := fill (n+2) a v
    have z : b (n+2) = v 0 := by simpa only [Nat.zero_add] using fillAbove (n+2) 0 a v
    have ra : Rigid (b (n+2)) := z.symm ▸ rigidVar 0
    have j : Reads (n+2) c s a := fun _ _ => .refl _
    have keep (t) : sub b (lift t) = t := by
      unfold lift
      rw [subRen,show (fun i => b (i+(n+2))) = v from funext (fun i => fillAbove (n+2) i a v),subId]
    have ans {t} (eq : Solves h t (s ⬝ c n)) :
        Enc (n+2) c p (guardBody n ident (lift t)) s ↔ s ⬝ c (n+1) ≈β ident := by
      refine (changeSides (readCode j p) (readCode j _)).trans
        ((guardIff ra (lift h) (lift t)).trans ?_)
      rw [keep,keep]
      unfold b
      rw [slot (show n+1 < n+2 by omega),slot (show n < n+2 by omega)]
      exact and_iff_left eq
    exact ⟨ans (.refl _),ans (ok _ cs)⟩
  · intro x cx
    have z : row (n+1) x (n+2) = v (n+1) := by
      simpa only [Nat.zero_add] using rowAbove (n+1) 0 x
    have ra : Rigid (row (n+1) x (n+2)) := z.symm ▸ rigidVar (n+1)
    have ans (t) :
        Solves (wrap (n+2) p) (wrap (n+2) (guardBody n ident (lift t))) x ↔
          x ≈β ident ∧ Solves (sub (row (n+1) x) (lift h)) (sub (row (n+1) x) (lift t)) (v n) := by
      refine (changeSides (residual ..) (residual ..)).trans ((wrap_iff ..).trans ?_)
      unfold p
      rw [guardIff ra,first cx,tail (by omega)]
    refine ⟨(ans h).trans (and_iff_left (.refl _)),fun e => ?_⟩
    have i := Conv.inst ((ans g).mp e).2 (unshift n k)
    simp only [sub,lift,recoverProgram,show unshift n k n = v k from if_pos rfl] at i
    exact bad i

end FrontierResearch.OpenInputs
