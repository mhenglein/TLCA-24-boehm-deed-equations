import FrontierResearch.Universal

namespace FrontierResearch.Slice
open T Plotkin Rows Trace
local infixl:72 " ⬝ " => T.ap

/-- With H from the stream, X stores H and its composition with eta expansion. -/
def other (h : T) := lam (wk h ⬝ eta (v 0))
def body (c : T) := v 0 ⬝ (v 1 ⬝ c ⬝ v 0)

theorem evaluate (h b) : other h ⬝ b ≈β h ⬝ eta b := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [sub,dropWk,subEta]
  exact .refl _

theorem valid : (Input 2 (body konst) ∧ EtaFree (wrap 2 (body konst))) ∧
    (Input 2 (body second) ∧ EtaFree (wrap 2 (body second))) := by
  simp [Input,body,konst,second,Neutral,Head]

/-- All closed tests returning X in slot one can pass while X itself fails.
This does not assert agreement away from that first slot. -/
theorem failure :
    ∃ p q x, Input 2 p ∧ Input 2 q ∧ EtaFree (wrap 2 p) ∧ EtaFree (wrap 2 q) ∧
      Closed x ∧ ¬ Solves (wrap 2 p) (wrap 2 q) x ∧
      ∀ c, Markers 2 c →
        (∃ s, Closed s ∧ s ⬝ c 1 ≈β x) ∧
        ∀ s, Closed s → s ⬝ c 1 ≈β x → Solves (normalized c p) (normalized c q) s := by
  obtain ⟨_,_,_,hs,hn,hb,all⟩ := Programs.enumeration
  obtain ⟨h,hh,ok,bad⟩ := witness hs hn hb all
  let x := pair h (other h)
  have ho : Closed (other h) :=
    ⟨scopeRen hh (fun _ i => Nat.succ_lt_succ i),by simp [eta,wk]⟩
  have hx : Closed x := ⟨⟨Nat.zero_lt_succ _,scopeRen hh (fun _ i => Nat.succ_lt_succ i)⟩,
    scopeRen ho (fun _ i => Nat.succ_lt_succ i)⟩
  have compare {s : Env} (a : s 1 ≈β x) :
      sub s (body konst) ≈β sub s (body second) ↔
        s 0 ⬝ (h ⬝ s 0) ≈β s 0 ⬝ (h ⬝ eta (s 0)) := by
    have l := (a.app (.refl konst)).trans (firstOf h (other h))
    have r := (a.app (.refl second)).trans (secondOf h (other h))
    exact changeSides ((Conv.refl _).app (l.app (.refl _)))
      ((Conv.refl _).app ((r.app (.refl _)).trans (evaluate h _)))
  obtain ⟨⟨p,ep⟩,⟨q,eq⟩⟩ := valid
  refine ⟨_,_,x,p,q,ep,eq,hx,?_,?_⟩
  · intro e
    have j := ((changeSides (residual ..) (residual ..)).trans (wrap_iff ..)).mp e
    have f := first hx 1
    have z := (compare (s:=row 1 x) (by rw [f]; exact .refl _)).mp j
    exact bad (cancel (rigidVar 0) (rigidVar 0) z).2
  · intro c hc
    refine ⟨⟨lam x,bigger hx _,?_⟩,?_⟩
    · apply Conv.trans (Par.beta (idle _) (idle _)).conv
      rw [fixed hx]; exact .refl _
    · intro s hsc e
      exact (Universal.deedRow p q hc).mpr ((compare (s:=fun i => s ⬝ c i) e).mpr
        ((Conv.refl _).app (ok _ ⟨hsc,hc.closed _ (by decide)⟩)))

end FrontierResearch.Slice
