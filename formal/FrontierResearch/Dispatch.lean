import FrontierResearch.Stream
import FrontierResearch.Extract

/-! A single finite program supplies all commands. The branch selector
and the two code generators are closed. -/
namespace FrontierResearch.Program
open T Budget Trace Commands Realizers
local infixl:72 " ⬝ " => T.ap

def pick (j w g f : T) := j ⬝ w ⬝ g ⬝ f ⬝ ident

theorem spend (n t σ a) (e : a 0 = ident) :
    Path 0 (feed (n+1) (sub σ (wrap (n+1) t)) a) (sub (fill (n+1) a σ) t) := by
  induction n generalizing σ with
  | zero =>
    have h := freeBeta (b:=sub (ext σ) t) (a:=a 0) (.inr (e.symm ▸ Simple.unit))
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

theorem select (i : Nat) (w g f : T) (h : i < 4) :
    Path 0 (pick (markers 4 i) w g f) (Realizers.args w g f i) := by
  have j := spend 3 (v i) v (Realizers.args w g f) rfl
  rw [subId,sub,slot h] at j
  exact j

def advance (i : T) := wrap 3 (v 0 ⬝ (v 1 ⬝ ren (· + 3) i ⬝ ident))

theorem advanceSub (σ i) : sub σ (advance i) = advance (sub σ i) := by
  rw [advance,subWrap]
  simp only [sub,subUnder]
  rfl

theorem advanceEq (i) : advance (num i) = num (i+1) := by
  rw [advance,fixedRen (numClosed _)]
  rfl

def runG (d i : T) := call (d ⬝ d) 2 i ident ident
def runF (d i x z : T) := call (d ⬝ d) 1 i x z
def runH (d i x : T) := runF d i x (runG d i)

def makeW (d x : T) :=
  lam (call (wk d ⬝ wk d) 3 (num 0) (runH (wk d) (num 0) (key (wk x) (v 0))) ident)

def branch (l r d j i x z : T) :=
  pick j (makeW d x)
    (Commands.pair (runH d (advance i) (realize (invoke r i) d)) (runG d i))
    (runF d i (realize (invoke l i) d) (Commands.pair (runH d (advance i) x) z))

def dispatch (l r : T) := wrap 5 (v 0 ⬝ branch l r (v 5) (v 4) (v 3) (v 2) (v 1))

theorem cmdSub (σ d j i x z) (h : j < 4) :
    sub σ (call d j i x z) = call (sub σ d) j (sub σ i) (sub σ x) (sub σ z) := by
  simp only [call,sub,fixed (selectorClosed h)]
  rfl

theorem subG (σ d i) : sub σ (runG d i) = runG (sub σ d) (sub σ i) := by
  rw [runG,cmdSub _ _ _ _ _ _ (by decide)]
  rfl

theorem subF (σ d i x z) : sub σ (runF d i x z) =
    runF (sub σ d) (sub σ i) (sub σ x) (sub σ z) := by
  rw [runF,cmdSub _ _ _ _ _ _ (by decide)]
  rfl

theorem subRunH (σ d i x) : sub σ (runH d i x) =
    runH (sub σ d) (sub σ i) (sub σ x) := by
  rw [runH,subF,subG]
  rfl

theorem subMakeW (σ d x) : sub σ (makeW d x) = makeW (sub σ d) (sub σ x) := by
  unfold makeW
  rw [sub,subCall _ _ _ _ _ (by decide),subRunH,subKey]
  simp only [sub,throughWk,fixed (numClosed _)]
  rfl

theorem subBranch {l r} (a : Closed l) (b : Closed r) (σ d j i x z) :
    sub σ (branch l r d j i x z) =
      branch l r (sub σ d) (sub σ j) (sub σ i) (sub σ x) (sub σ z) := by
  have subPair (p q) : sub σ (Commands.pair p q) =
      Commands.pair (sub σ p) (sub σ q) := rfl
  simp only [branch,pick,sub,subMakeW,subPair,subRunH,subF,subG,realizeSub,
    subInvoke,advanceSub,fixed a,fixed b]
  rfl

theorem dispatchPath {l r} (a : Closed l) (b : Closed r) (j : Nat) (i x z) :
    let t := dispatch l r
    Path 0 (call (result t) j i x z) (branch l r (gate t) (markers 4 j) i x z) := by
  let t := dispatch l r
  let env := push ident (push z (push x (push i (one (markers 4 j)))))
  have h := deliver 4 (branch l r (v 5) (v 4) (v 3) (v 2) (v 1)) (selfEnv t) env
  rw [sub,subBranch a b] at h
  exact joinFree h (identity _)


theorem runHPath (d i : T) {x y} (h : Path 0 x y) :
    Path 0 (runH d i x) (runH d i y) := callPath h .nil

theorem makeWEq (t x) : makeW (gate t) x = nextW (alphabet t) x := by
  rw [makeW,show wk (gate t) = gate t from fixedRen (gateData _).1 _]
  rfl

theorem dispatches {l r σ n} (hl : Closed l) (hr : Closed r)
    (h : ∀ i, Scope n (σ i))
    (ok : ∀ i, Path 0 (invoke l (num i)) (tree (scriptA n σ i)) ∧
      Path 0 (invoke r (num i)) (tree (rhs n σ listing i))) :
    Works (alphabet (dispatch l r)) n σ listing := by
  let t := dispatch l r
  constructor
  · intro i x z
    apply joinFree (dispatchPath hl hr 1 (num i) x z)
    dsimp only [branch]
    rw [advanceEq]
    apply joinFree (select 1 _ _ _ (by decide))
    have e := materialize (ok i).1 (gate t)
    rw [scriptEq _ h] at e
    exact callPath e .nil
  · intro i
    apply joinFree (dispatchPath hl hr 2 (num i) ident ident)
    dsimp only [branch]
    rw [advanceEq]
    apply joinFree (select 2 _ _ _ (by decide))
    have e := materialize (ok i).2 (gate t)
    rw [rhsEq _ h] at e
    exact ((runHPath _ _ e).arg (tag 2)).app _
  · intro x
    apply joinFree (dispatchPath hl hr 3 (num 0) x ident)
    dsimp only [branch]
    rw [makeWEq]
    exact select 3 _ _ _ (by decide)

/-- This discharges the last existential premise of the uniform
profile argument. The source of the command is an ordinary finite term. -/
theorem implemented : Dispatchers listing := by
  intro m a n h
  obtain ⟨l,r,hl,hr,g⟩ := generate m a n
  exact ⟨_,dispatches hl hr h g⟩

end FrontierResearch.Program
