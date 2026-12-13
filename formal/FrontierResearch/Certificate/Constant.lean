import FrontierResearch.Queue
import FrontierResearch.Plotkin

/-! A closed-argument constant. Use the ports of Plotkin's diagram,
but pair every enumerated sample with I rather than its eta expansion.
Only the inequality at one fresh variable is needed. -/
namespace FrontierResearch.Certificate.Constant
open T Trace Plotkin
local infixl:72 " ⬝ " => T.ap

def diagram (n b r s : T) :=
  let next := r ⬝ (n ⬝ s)
  let t := next ⬝ konst
  let g := next ⬝ second
  pair (triple (loop ⬝ (b ⬝ s)) g t)
    (fire (loop ⬝ ident) g t ⬝ (r ⬝ s ⬝ second))

def tie (n b : T) :=
  let w := lam (lam (diagram n b (v 1 ⬝ v 1) (v 0)))
  w ⬝ w

theorem closed {n b} (hn : Closed n) (hb : Closed b) : Closed (tie n b) := by
  have h : Scope 2 (diagram n b (v 1 ⬝ v 1) (v 0)) := by
    simp [diagram,pair,triple,wk,fire,loop,delta,ident,konst,second,
      fixedRen hn,fixedRen hb,fixedRen shut,up,bigger hn 3,bigger hn 4,bigger hb 4,bigger shut 3]
  exact ⟨h,h⟩

def tableAt (n b s) := tie n b ⬝ s ⬝ konst
def stepAt (n b s) := tie n b ⬝ s ⬝ second
def compare (n b s x) := fire (loop ⬝ x) (stepAt n b s) (tableAt n b s)

theorem equations {n b} (hn : Closed n) (hb : Closed b) (s) :
    tableAt n b s ≈β triple (loop ⬝ (b ⬝ s)) (stepAt n b (n ⬝ s)) (tableAt n b (n ⬝ s)) ∧
    stepAt n b s ≈β compare n b (n ⬝ s) ident ⬝ stepAt n b s := by
  let w := lam (lam (diagram n b (v 1 ⬝ v 1) (v 0)))
  have e := full 2 (diagram n b (v 1 ⬝ v 1) (v 0)) (push s (one w))
  have idc : Closed ident := by simp [Closed,ident]
  conv at e =>
    rhs
    simp only [diagram,subPair,subTriple,subFire,sub,fixed hn,fixed hb,
      fixed idc,fixedI,fixedJ,fixedLoop]
  exact ⟨(e.app (.refl konst)).trans (firstOf ..),
    (e.app (.refl second)).trans (secondOf ..)⟩

theorem onSample {n b} (hn : Closed n) (hb : Closed b) (s x) (k : Nat)
    (h : b ⬝ Nat.repeat (ap n) k s ≈β x) :
    compare n b s x ≈β compare n b s ident := by
  have move (u y) : compare n b u y ≈β
      fire (loop ⬝ (b ⬝ u)) (compare n b (n ⬝ u) y ⬝ stepAt n b u) (tableAt n b u) := by
    have p (i) (a : i < 3) := (((equations hn hb u).1).app (.refl (port i))).trans
      (ports _ _ _ a)
    exact (unfoldFire ..).trans (fireCongr (p 2 (by decide))
      ((fireCongr (.refl _) (p 1 (by decide)) (p 0 (by decide))).app (.refl _)) (.refl _))
  induction k generalizing s with
  | zero =>
    exact (fireCongr ((Conv.refl loop).app h.symm) (equations hn hb s).2 (.refl _)).trans
      (move s ident).symm
  | succ k ih =>
    apply (changeSides (move s x) (move s ident)).mpr
    have commute (i : Nat) : Nat.repeat (ap n) (i+1) s = Nat.repeat (ap n) i (n ⬝ s) := by
      induction i with
      | zero => rfl
      | succ i j => exact congrArg (ap n) j
    rw [commute] at h
    exact fireCongr (.refl _) ((ih _ h).app (.refl _)) (.refl _)

/-- Closed samples have one value, but a fresh variable does not. -/
theorem witness : ∃ h, Closed h ∧ (∀ x, Closed x → h ⬝ x ≈β h ⬝ ident) ∧
    ¬ h ⬝ v 0 ≈β h ⬝ ident := by
  obtain ⟨s,n,b,hs,hn,hb,all⟩ := Programs.enumeration
  have a : Closed (stepAt n b s) := ⟨⟨closed hn hb,hs⟩,by simp [second]⟩
  have t : Closed (tableAt n b s) := ⟨⟨closed hn hb,hs⟩,by simp [konst]⟩
  let h := lam (compare n b s (v 0))
  have eval (x) : h ⬝ x ≈β compare n b s x := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [compare,subFire,sub,sub,fixedLoop,fixed a,fixed t]
    exact .refl _
  have l : Closed loop := by simp [Closed,loop,delta]
  have ch : Closed h := ⟨⟨⟨⟨bigger shut 1,bigger l 1,by change 0 < 1; decide⟩,
    bigger a 1⟩,bigger t 1⟩,bigger shut 1⟩
  refine ⟨h,ch,?_,?_⟩
  · intro x hx
    obtain ⟨k,e⟩ := all x hx
    exact (changeSides (eval x) (eval ident)).mpr (onSample hn hb _ _ k e)
  · intro bad
    have fly : Flight true (compare n b s (v 0)) :=
      Flight.call (i:=true) (j:=false) (fun _ => rfl) (by simp)
    have keep {u w k} (r : Run k u w) (f : Flight true u) : Flight true w := by
      induction r with
      | nil => exact f
      | step g _ ih => exact ih (f.step g)
    obtain ⟨_,_,_,f,g⟩ := (eval (v 0)).symm.trans bad
    have safe : Protected 0 (h ⬝ ident) := closedSafe ⟨ch,by simp [ident]⟩
    have lift {u w k} (r : Run k u w) (e : Protected 0 u) : Protected 0 w := by
      induction r with
      | nil => exact e
      | step j _ ih => exact ih (e.step j)
    exact (lift g safe).miss ((keep f fly).hit rfl)

end FrontierResearch.Certificate.Constant
