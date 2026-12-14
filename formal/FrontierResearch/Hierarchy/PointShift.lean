import FrontierResearch.Rows

/-! Free expressions at arbitrary depths, with the local indices
below that depth available for extra binders or marked names. -/
namespace FrontierResearch.Hierarchy.Layer
open T Rows Trace Plotkin
local infixl:72 " ⬝ " => T.ap

def over (n : Nat) (p) := ren (fun i => i+n) p

def Above (n m : Nat) (σ : Env) := ∀ i, σ (i+n) = v (i+m)
def Higher (n m : Nat) (r : Nat → Nat) := ∀ i, r (i+n) = i+m

variable {n m k : Nat} {σ : Env} {r : Nat → Nat} {p q : T}

theorem Above.atMark (h : Above n m σ) : σ n = v m := by simpa using h 0

theorem Above.next (h : Above n m σ) : Above (n+1) (m+1) σ :=
  fun i => by simpa [Nat.add_assoc,Nat.add_comm 1] using h (i+1)

theorem Above.more (h : Above n m σ) : Above (n+1) (m+1) (ext σ) := by
  intro i
  simp [← Nat.add_assoc,ext,h i]

theorem Higher.atMark (h : Higher n m r) : r n = m := by simpa using h 0

theorem Higher.next (h : Higher n m r) : Higher (n+1) (m+1) r :=
  fun i => by simpa [Nat.add_assoc,Nat.add_comm 1] using h (i+1)

theorem Higher.more (h : Higher n m r) : Higher (n+1) (m+1) (up r) := by
  intro i
  simp [← Nat.add_assoc,up,h i]

theorem higherSucc (n) : Higher n (n+1) Nat.succ := fun _ => rfl
theorem aboveOne (n p) : Above (n+1) n (one p) := fun _ => rfl

theorem subOver (h : Above n m σ) (p) : sub σ (over n p) = over m p := by
  unfold over
  have g := renSub p (fun i => i+m) v
  rw [subId] at g
  rw [subRen,g]
  exact congrArg (fun s => sub s p) (funext h)

theorem renOver (h : Higher n m r) (p) : ren r (over n p) = over m p := by
  rw [over,renRen]
  exact congrArg (fun f => ren f p) (funext h)

theorem overZero (p) : over 0 p = p := by
  have g := renSub p (fun i => i+0) v
  simpa [over] using g

theorem overSucc (n p) : wk (over n p) = over (n+1) p :=
  renOver (higherSucc n) _

theorem overOne (p) : over 1 p = wk p := rfl
theorem overTwo (p) : over 2 p = wk (wk p) := by
  rw [← overOne p,overSucc]

theorem overClosed (cp : Closed p) (n) : over n p = p := fixedRen cp _

theorem overScope (n) (s : Scope k p) : Scope (k+n) (over n p) :=
  scopeRen s (fun _ h => Nat.add_lt_add_right h n)

theorem overReflect (e : over n p ≈β over n q) : p ≈β q := by
  induction n with
  | zero => simpa only [overZero] using e
  | succ n ih =>
    rw [← overSucc,← overSucc] at e
    apply ih
    simpa only [dropWk] using e.inst (one ident)

end FrontierResearch.Hierarchy.Layer
