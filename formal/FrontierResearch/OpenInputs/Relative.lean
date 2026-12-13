import FrontierResearch.Plotkin
import FrontierResearch.Queue
import FrontierResearch.Sharp

/-! Relativize C006 to all terms in a fixed finite parameter context.
The stream carries the parameters as data. Its two operators stay closed. -/
namespace FrontierResearch.OpenInputs
open T Trace Plotkin
local infixl:72 " ⬝ " => T.ap

/-- Lift the C007 enumeration. An arbitrary term in scope k is the
application of a closed reader to the k-tuple of variables, up to beta. -/
theorem relativeStream (k : Nat) :
    ∃ s n b, Scope k s ∧ Closed n ∧ Closed b ∧
      ∀ x, Scope k x → ∃ i, b ⬝ Nat.repeat (ap n) i s ≈β x := by
  obtain ⟨s,n,b,hs,hn,hb,all⟩ := Programs.enumeration
  let t := table k v
  let next := lam (pair (n ⬝ (v 0 ⬝ konst)) (v 0 ⬝ second))
  let out := lam (b ⬝ (v 0 ⬝ konst) ⬝ (v 0 ⬝ second))
  have bound {i a d} (ha : Scope i a) (hd : Scope i d) : Scope i (pair a d) :=
    ⟨⟨Nat.zero_lt_succ _,scopeRen ha (fun _ h => Nat.succ_lt_succ h)⟩,
       scopeRen hd (fun _ h => Nat.succ_lt_succ h)⟩
  have i : Scope k t := tableScope (fun _ h => h)
  have j : Closed next := bound ⟨bigger hn _,by simp [konst]⟩ (by simp [second])
  have l : Closed out := ⟨⟨bigger hb _, by simp [konst]⟩,by simp [second]⟩
  refine ⟨pair s t,next,out,bound (bigger hs _) i,j,l,?_⟩
  intro x hx
  obtain ⟨r,e⟩ := all _ (Sharp.readerClosed hx)
  let stateAt := fun m => Nat.repeat (ap next) m (pair s t)
  have read (m) :
      stateAt m ⬝ konst ≈β Nat.repeat (ap n) m s ∧ stateAt m ⬝ second ≈β t := by
    induction m with
    | zero => exact ⟨firstOf ..,secondOf ..⟩
    | succ m ih =>
      have st : stateAt (m+1) ≈β
          pair (n ⬝ (stateAt m ⬝ konst)) (stateAt m ⬝ second) := by
        change next ⬝ stateAt m ≈β _
        unfold next
        apply Conv.trans (Par.beta (idle _) (idle _)).conv
        rw [subPair,sub,fixed hn]
        exact .refl _
      exact ⟨((st.app (.refl _)).trans (firstOf ..)).trans ((Conv.refl _).app ih.1),
        ((st.app (.refl _)).trans (secondOf ..)).trans ih.2⟩
  refine ⟨r,?_⟩
  change out ⬝ stateAt r ≈β x
  unfold out
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,fixed hb,fixedI,fixedJ,one]
  exact ((((Conv.refl b).app (read r).1).trans e).app (read r).2).trans (Sharp.unpack hx)

/-- One pair agrees on every argument over k names and separates a
new name. We close the old names only in the proof of separation. -/
theorem relativePrograms (k : Nat) :
    ∃ h g, Scope k h ∧ Scope k g ∧ (∀ y, Scope k y → Solves h g y) ∧
      ¬ Solves h g (v k) := by
  obtain ⟨s,n,b,hs,hn,hb,all⟩ := relativeStream k
  let z := aux n b s
  let t := state n b s
  have hz : Scope k z := ⟨⟨bigger (runClosed hn hb) _,hs⟩,by simp [second]⟩
  have ht : Scope k t := ⟨⟨bigger (runClosed hn hb) _,hs⟩,by simp [konst]⟩
  let h := lam (fire (loop ⬝ v 0) (wk z) (wk t))
  let g := lam (fire (loop ⬝ eta (v 0)) (wk z) (wk t))
  have bound {a} (ha : Scope (k+1) a) : Scope k (lam (fire (loop ⬝ a) (wk z) (wk t))) :=
    ⟨⟨⟨⟨bigger shut _,by simp [loop,delta],ha⟩,
      scopeRen hz (fun _ h => Nat.succ_lt_succ h)⟩,
      scopeRen ht (fun _ h => Nat.succ_lt_succ h)⟩,bigger shut _⟩
  have eval (y) : Solves h g y ↔
      Plotkin.test n b s y ≈β Plotkin.test n b s (eta y) := by
    apply changeSides
    · unfold h
      apply Conv.trans (Par.beta (idle _) (idle _)).conv
      rw [subFire,dropWk,dropWk,sub,fixedLoop]
      exact .refl _
    · unfold g
      apply Conv.trans (Par.beta (idle _) (idle _)).conv
      rw [subFire,dropWk,dropWk,sub,fixedLoop,subEta]
      exact .refl _
  refine ⟨h,g,bound (by simp),bound (by simp [eta,wk]),?_,?_⟩
  · intro y hy
    obtain ⟨i,e⟩ := all y hy
    exact (eval y).mpr (propagate hn hb s y i e)
  · intro e
    let σ : Env := fun i => if i = k then v 0 else ident
    have closed : ∀ i, i < k → Closed (σ i) := by
      intro i hi
      simp [σ,Nat.ne_of_lt hi,Closed,ident]
    have bad := ((eval _).mp e).inst σ
    simp only [Plotkin.test,subFire,sub,subEta,fixedLoop,show σ k = v 0 from if_pos rfl] at bad
    exact separate (scopeSub hz closed) (scopeSub ht closed) bad

end FrontierResearch.OpenInputs
