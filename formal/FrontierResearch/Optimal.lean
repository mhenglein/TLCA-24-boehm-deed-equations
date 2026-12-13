import FrontierResearch.Fixed
import FrontierResearch.Rows

namespace FrontierResearch.Sharp
open T Rows Plotkin
local infixl:72 " ⬝ " => T.ap

theorem fresh {x} (hx : Closed x) (n) : ¬ (v n ≈β x) := by
  intro h
  have a := h.inst (fun _ => ident)
  have b := h.inst (fun _ => konst)
  rw [sub,fixed hx] at a b
  have e := uniqueNF (p:=ident) (q:=konst) trivial trivial (a.trans b.symm)
  contradiction

/-- The two equations share the left side. At I it already has a normal residual.
The fixed tuple cannot distinguish membership, even with an arbitrary reading
of the one bit returned. -/
theorem oneBit {n} (s : Env) (hb : Closed (s n)) :
    let u := row (n+1) ident
    ∃ p q r, Input (n+2) p ∧ Input (n+2) q ∧ Input (n+2) r ∧
      Normal (sub u p) ∧ sub u p ≈β sub u q ∧ ¬ sub u p ≈β sub u r ∧
      (sub s p ≈β sub s q ↔ sub s p ≈β sub s r) := by
  let u := row (n+1) ident
  have a : u (n+1) = ident := first (by simp [Closed,ident]) _
  have b : u n = v n := tail (by omega) _
  by_cases la : ∃ t, s n ≈β lam t
  · obtain ⟨t,h⟩ := la
    have l := ((etaCongr h).trans (etaLam t)).trans h.symm
    let p := v n ⬝ v n
    let r := v n ⬝ eta (v n)
    have hp : Input (n+2) p := by simp [Input,p,Neutral,Head]
    have hr : Input (n+2) r := by simp [Input,r,Neutral,Head,eta,Trace.wk]
    refine ⟨p,p,r,hp,hp,hr,?_,.refl _,?_,iff_of_true (.refl _) ?_⟩
    · change Normal (u n ⬝ u n)
      simp [b,Head]
    · change ¬ (u n ⬝ u n ≈β u n ⬝ eta (u n))
      rw [b]
      exact fun e => rigidVar n _ (cancel (rigidVar n) (rigidVar n) e).2
    · exact (Conv.refl (s n)).app l.symm
  have l : Rigid (s n) := fun t j => la ⟨t,j⟩
  by_cases hi : s (n+1) ≈β ident
  · obtain ⟨sc,nf⟩ := frozen (d:=n+1) (bigger hb (n+2)) (by omega)
    let r := v (n+1) ⬝ freeze (n+1) (s n)
    have hp : Input (n+2) (v n) := by simp [Input,Neutral,Head]
    have hr : Input (n+2) r := by simp [Input,r,Neutral,Head,sc,nf]
    have recover {t : Env} (e : t (n+1) ≈β ident) : sub t r ≈β s n := by
      have j := thaw e (s n)
      rw [fixed hb] at j
      exact (e.app j).trans (identity _)
    refine ⟨_,_,_,hp,hp,hr,?_,.refl _,?_,iff_of_true (.refl _) (recover hi).symm⟩
    · change Normal (u n)
      rw [b]; trivial
    · intro e
      have d : u n ≈β s n := e.trans (recover (t:=u) (a.symm ▸ Conv.refl _))
      rw [b] at d
      exact fresh hb n d
  · let p := v n ⬝ ident
    let q := v n ⬝ v (n+1)
    let r := v n ⬝ konst
    have hp : Input (n+2) p := by simp [Input,p,Neutral,Head,ident]
    have hq : Input (n+2) q := by simp [Input,q,Neutral,Head]
    have hr : Input (n+2) r := by simp [Input,r,Neutral,Head,konst]
    have ne : ¬ (ident ≈β konst) := fun e => by
      have := uniqueNF (p:=ident) (q:=konst) trivial trivial e
      contradiction
    refine ⟨_,_,_,hp,hq,hr,?_,?_,?_,iff_of_false ?_ ?_⟩
    · change Normal (u n ⬝ ident)
      simp [b,Head,ident]
    · change u n ⬝ ident ≈β u n ⬝ u (n+1)
      rw [a]; exact .refl _
    · change ¬ (u n ⬝ ident ≈β u n ⬝ konst)
      rw [b]; exact fun e => ne (cancel (rigidVar n) (rigidVar n) e).2
    · exact fun e => hi (cancel l l e).2.symm
    · exact fun e => ne (cancel l l e).2

theorem optimal {n c} (hc : Markers (n+2) c) (s) (hs : Closed s) :
    ∃ p q r, Input (n+2) p ∧ Input (n+2) q ∧ Input (n+2) r ∧
      Normal (sub (row (n+1) ident) p) ∧
      Solves (wrap (n+2) p) (wrap (n+2) q) ident ∧
      ¬ Solves (wrap (n+2) p) (wrap (n+2) r) ident ∧
      (Enc (n+2) c p q s ↔ Enc (n+2) c p r s) := by
  let t := fun i => s ⬝ c i
  obtain ⟨p,q,r,hp,hq,hr,np,yes,no,e⟩ := oneBit (n:=n) t ⟨hs,hc.closed n (by omega)⟩
  have j : Reads (n+2) c s t := fun _ _ => .refl _
  have orig (w) := (changeSides (residual (n+1) p ident) (residual (n+1) w ident)).trans
    (wrap_iff ..)
  exact ⟨_,_,_,hp,hq,hr,np,(orig q).mpr yes,fun h => no ((orig r).mp h),
    (encoded hp hq j).trans (e.trans (encoded hp hr j).symm)⟩

end FrontierResearch.Sharp
