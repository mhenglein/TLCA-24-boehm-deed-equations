import FrontierResearch.Emit

/-! Substitution of the protected operator commutes with painting.
Consequently both code streams can be generated before choosing the
dispatcher that will appear inside them. -/
namespace FrontierResearch.Program
open T Commands Realizers Budget Diagram
local infixl:72 " ⬝ " => T.ap

def alphabet (t : T) : Alphabet := ⟨t,num,numClosed,numNormal,numInj⟩

def selfEnv (t : T) := fun _ : Nat => gate t

def replace (σ : Env) (u : Piece) : Piece := (u.1, sub σ u.2)

theorem subCall (σ z c x a) (h : c < 4) :
    sub σ (call z c (num 0) x a) = call (sub σ z) c (num 0) (sub σ x) (sub σ a) := by
  simp only [call,sub,fixed (selectorClosed h),fixed (numClosed 0)]
  rfl

theorem subStamp (σ z u) :
    sub σ (stamp z (num 0) u) = stamp (sub σ z) (num 0) (sub σ u) := by
  rw [stamp,subCall _ _ _ _ _ (by decide),subCall _ _ _ _ _ (by decide)]
  rfl

theorem subShow (σ z u) : sub σ (showTerm z (num 0) u) =
    showTerm (sub σ z) (num 0) (replace σ u) := by
  unfold showTerm replace
  simp only
  split
  · rfl
  · rw [subCall _ _ _ _ _ (by decide),subStamp]
    rfl

theorem subExtend (σ z u w) : replace σ (extendPiece z (num 0) u w) =
    extendPiece (sub σ z) (num 0) (replace σ u) (replace σ w) := by
  unfold extendPiece
  by_cases h : u.1 = 0
  · have e : (replace σ u).1 = 0 := h
    rw [if_pos h,if_pos e]
    change (0,sub σ (u.2 ⬝ showTerm z (num 0) w)) = _
    rw [sub,subShow]
    rfl
  · have e : (replace σ u).1 ≠ 0 := h
    rw [if_neg h,if_neg e]
    change (1,sub σ (key (stamp z (num 0) u.2) (showTerm z (num 0) w))) = _
    rw [subKey,subStamp,subShow]
    rfl

theorem headEq (t d) : sub (under d (selfEnv t)) (slotHead d) = start t := by
  have h := lifted (selfEnv t) d 0
  rw [Nat.zero_add] at h
  unfold selfEnv at *
  rw [fixedRen (gateData t).1] at h
  rw [slotHead,sub,sub]
  exact congrArg (fun x => x ⬝ x) h

theorem instantiate (t : T) {σ : Env} (h : ∀ i, Closed (σ i)) (p : T) (d) :
    replace (under d (selfEnv t)) (paint slotHead (num 0) σ p d) =
      paint (fun _ => start t) (num 0) σ p d := by
  induction p generalizing d with
  | v i =>
    rw [paint,paint]
    split
    · simp only [replace,sub,localSlot _ ‹_›]
    · simp only [replace,Commands.atom,sub,fixed (tagClosed _),fixed (h _)]
  | ap f a l r =>
    rw [paint,paint,subExtend,headEq,l,r]
  | lam b l =>
    rw [paint,paint]
    change (0,lam (sub (under (d+1) (selfEnv t)) _)) = _
    rw [subShow,headEq,l]

theorem scriptEq (t : T) {σ : Env} {n} (h : ∀ i, Scope n (σ i)) (i) :
    run (scriptA n σ i) (gate t) = lhs (alphabet t) n σ listing i :=
  congrArg Prod.snd (instantiate t (σ:=saved n σ) (fun j => (scopeWrap ..).mpr (h j))
    (listing.body i) 0)

theorem rhsEq (t : T) {σ : Env} {n} (h : ∀ i, Scope n (σ i)) (i) :
    run (rhs n σ listing i) (gate t) = rhs n σ listing i :=
  fixed (show Closed (rhs n σ listing i) from
    ⟨tagClosed 0,(scopeWrap ..).mpr (substituted h _)⟩) _

/-- The two closed generators know the finite row but never receive
the future dispatcher or its beta class. -/
theorem generate (m : Nat) (a : Env) (n : Nat) :
    ∃ l r, Closed l ∧ Closed r ∧ ∀ i,
      Path 0 (invoke l (num i)) (tree (scriptA n (padRow m a) i)) ∧
      Path 0 (invoke r (num i)) (tree (rhs n (padRow m a) listing i)) := by
  obtain ⟨l,u,x⟩ := (scriptMaps (padded m a) n).given
  obtain ⟨r,w,y⟩ := (valueMaps (padded m a) n).given
  exact ⟨l,r,u,w,fun i => ⟨x i _ Path.nil,y i _ Path.nil⟩⟩

end FrontierResearch.Program
