import FrontierResearch.Budget
import FrontierResearch.Labels

/-! The delayed program, including the requirement that the first call
cannot be released by any number of free parallel steps. -/
namespace FrontierResearch.Budget
open T Universal Trace
local infixl:72 " ⬝ " => T.ap

theorem joinFree {p q r} (h : Path 0 p q) (j : Path 0 q r) : Path 0 p r := h.chain j

theorem applyFree {p q x y} (h : Path 0 p q) (j : Path 0 x y) :
    Path 0 (p ⬝ x) (q ⬝ y) := joinFree (h.app x) (j.arg q)

theorem identity (t) : Path 0 (ident ⬝ t) t :=
  freeBeta (b:=v 0) (.inl .unit)

theorem unguard {s : Env} {d} (hd : sub s d = ident) (t) :
    Path 0 (sub s (compile d t)) (sub s t) := by
  induction t generalizing s d with
  | v => exact .nil
  | lam t ih =>
    apply Path.abs
    apply ih
    rw [throughWk,hd]
    rfl
  | ap f a u w =>
    simp only [compile,sub,hd]
    exact applyFree (joinFree (identity _) (u hd)) (joinFree (identity _) (w hd))

theorem Path.feed {m p q} (h : Path m p q) (n s) :
    Path m (FrontierResearch.feed n p s) (FrontierResearch.feed n q s) := by
  induction n generalizing p q with
  | zero => exact h
  | succ n ih => exact ih (h.app _)

/-- Earlier applications contract under a block of binders. Only the
last step needs a simple function (a sender) or a simple argument. -/
theorem feedFree (n t σ a) (last : Simple (lam t) ∨ Simple (a 0)) :
    Path 0 (feed (n+1) (sub σ (wrap (n+1) t)) a) (sub (fill (n+1) a σ) t) := by
  induction n generalizing σ with
  | zero =>
    have h := freeBeta (b:=sub (ext σ) t) (a:=a 0) (last.imp_left (·.subst σ))
    rw [subSub] at h
    have j : (fun i => sub (one (a 0)) (ext σ i)) = push (a 0) σ := by
      funext i; cases i <;> simp [one,ext,push,subRen]
    rw [j] at h
    exact h
  | succ n ih =>
    have h := freeBeta (b:=sub (ext σ) (wrap (n+1) t)) (a:=a (n+1)) (.inl .many)
    rw [subSub] at h
    have j : (fun i => sub (one (a (n+1))) (ext σ i)) = push (a (n+1)) σ := by
      funext i; cases i <;> simp [one,ext,push,subRen]
    rw [j] at h
    exact joinFree (h.feed (n+1) a) (ih _)

/-- The final sender ensures the last contraction is free even after
arbitrary substitutions into the body. -/
theorem deliver (n t s a) :
    Path 0 (feed (n+1) (sub s (wrap (n+1) (v 0 ⬝ t))) a)
      (sub (fill (n+1) a s) (v 0 ⬝ t)) :=
  feedFree n _ s a (.inl .send)

/-- The source program t has one parameter for the protected operator.
We put that parameter in slot d and translate applications with slot i.
In named notation M = λp q i d k. k (compile i t[d]). -/
def message (t : T) := compile (v 2) (sub (fun _ => v 1) t)
def program (t : T) := wrap 5 (v 0 ⬝ message t)
def gate (t : T) := lam (v 0 ⬝ program t ⬝ v 0 ⬝ ident)
def start (t : T) := gate t ⬝ gate t
def released (t : T) := gate t ⬝ program t ⬝ gate t ⬝ ident
def result (t : T) := sub (fun _ => gate t) t

theorem programData (t) : Closed (program t) ∧ Normal (program t) := by
  obtain ⟨m,l⟩ := Diagram.finiteScope t
  have e : Scope 5 (sub (fun _ => v 1) t) := scopeSub l (by simp)
  obtain ⟨s,g⟩ := compiled (d:=v 2) (by simp [Input,Neutral,Head]) e
  have c : Closed (program t) := ⟨Nat.zero_lt_succ _,s⟩
  have n : Normal (program t) := ⟨by simp [Head],trivial,g⟩
  exact ⟨c,n⟩

theorem gateData (t) : Closed (gate t) ∧ Normal (gate t) := by
  obtain ⟨c,n⟩ := programData t
  simp [gate,Closed,ident,Head,n,Plotkin.bigger c 1]

theorem openGate (t) (a) :
    sub (one a) (v 0 ⬝ program t ⬝ v 0 ⬝ ident) = a ⬝ program t ⬝ a ⬝ ident := by
  simp only [sub, fixed (programData t).1]
  rfl

theorem unlock (t) : Step true (start t) (released t) := by
  unfold released
  rw [← openGate]
  exact .beta (.inl rfl) (stay _ _) (stay _ _)

def args (t : T) : Env :=
  push ident (push (gate t) (push ident (push (program t) (push (program t) v))))

theorem finish (t) : Path 0 (released t) (result t) := by
  have e := freeBeta (b:=v 0 ⬝ program t ⬝ v 0 ⬝ ident)
    (a:=program t) (.inr .many)
  rw [openGate] at e
  have g := deliver 4 (message t) v (args t)
  rw [subId] at g
  refine joinFree ((e.app _).app _) (joinFree g ?_)
  let s := fill 5 (args t) v
  change Path 0 (ident ⬝ sub s (message t)) (result t)
  apply joinFree (identity _)
  have u := unguard (d:=v 2) (s:=s) rfl (sub (fun _ => v 1) t)
  rw [subSub] at u
  exact u

theorem release (t) : Path 1 (start t) (result t) :=
  .step (unlock t) (finish t)

theorem gateBlocked (t) : ¬ Simple (gate t) := by
  intro j
  unfold gate at j
  cases j

/-- The heads in D D are normal. No computation in either one can
change the opening. -/
theorem startStep {t w u} (h : Step w (start t) u) :
    u = start t ∨ (w = true ∧ u = released t) := by
  have exactGate {u} (e : Par (gate t) u) : u = gate t := still (gateData t).2 e
  unfold start gate at h
  cases h with
  | app a b => left; rw [exactGate a.par,exactGate b.par]; rfl
  | beta e a b =>
    rcases e with ok|i|i
    · have r := lam.inj (exactGate (.abs a.par))
      right
      refine ⟨ok,?_⟩
      rw [r,exactGate b.par,openGate]
      rfl
    · exact (gateBlocked t i).elim
    · exact (gateBlocked t i).elim

theorem opened {t w u} (h : Step w (start t) u) :
    u = start t ∨ (w = true ∧ Path 0 u (result t)) := by
  rcases startStep h with e|⟨e,rfl⟩
  · exact .inl e
  · exact .inr ⟨e,finish _⟩

/-- A normal message index cannot change while the gate is waiting.
If the call opens, the remainder of that side has strictly smaller cost. -/
theorem splitCall {t a n u} (na : Normal a) (h : Path n (start t ⬝ a) u) :
    u = start t ⬝ a ∨ ∃ k, n = k+1 ∧ Path k (released t ⬝ a) u := by
  generalize e : start t ⬝ a = b at h
  induction h with
  | nil => exact .inl rfl
  | @step w _ _ _ _ i j ih =>
    subst_vars
    cases i with
    | app l f =>
      have z := still na f.par
      subst_vars
      rcases startStep l with rfl|⟨rfl,rfl⟩
      · rcases ih rfl with r|⟨k,hk,h⟩
        · exact .inl r
        · exact .inr ⟨_,by rw [hk]; omega,Path.step (stay w _) h⟩
      · exact .inr ⟨_,rfl,j⟩

theorem waiting {t a u} (na : Normal a) (h : Path 0 (start t ⬝ a) u) :
    u = start t ⬝ a := by
  rcases splitCall na h with e|⟨_,bad,_⟩
  · exact e
  · contradiction

/-- A program can ask for another call to the very same gate. -/
theorem returnsSelf :
    let t := v 0 ⬝ v 0
    Path 1 (start t) (start t) := release _

end FrontierResearch.Budget
