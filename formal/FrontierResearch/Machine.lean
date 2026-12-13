import FrontierResearch.Decoder
/-!
A finite family of closed states. State i evaluates its argument by a
classifier, then either calls another state or starts a passive stack.
The self argument is a table of the programs before self application.
-/
namespace FrontierResearch.Machine
open T Plotkin Observe Rows
local infixl:72 " ⬝ " => T.ap

def branch (n k i : Nat) (z x : T) (j : Nat) :=
  if j < n then z ⬝ markers n j ⬝ z else passive n k i ⬝ x

def program (n k i : Nat) (c : T) :=
  wrap 2 (feed (n+1) (c ⬝ v 0) (branch n k i (v 1) (v 0)))

theorem safe {n i c} (a : i < n) (k) (h : Closed c) : Closed (program n k i c) := by
  apply scopeFeed (m:=n+1) (n:=2) (f:=c ⬝ v 0) (a:=branch n k i (v 1) (v 0)) ⟨bigger h _,by simp⟩
  intro j _
  unfold branch
  split
  · rename_i l
    exact ⟨⟨by simp,bigger (selectorClosed l) _⟩,by simp⟩
  · exact ⟨bigger (passiveClosed (i:=i) (n:=n) (by omega) k) _,by simp⟩

theorem run {n i c} (a : i < n) (k) (h : Closed c) (z x) :
    program n k i c ⬝ z ⬝ x ≈β feed (n+1) (c ⬝ x) (branch n k i z x) := by
  let s := push x (one z)
  apply Conv.trans (full 2 (feed (n+1) (c ⬝ v 0) (branch n k i (v 1) (v 0))) s)
  rw [subFeed,sub,fixed h]
  apply feedEq (.refl _)
  intro j _
  unfold branch
  split
  · rename_i l
    simp only [sub,fixed (selectorClosed l)]
    exact .refl _
  · simp only [sub,fixed (passiveClosed (n:=n) (i:=i) (by omega) k)]
    exact .refl _

def state (n k : Nat) (c : Env) (i : Nat) :=
  if i < n then program n k i (c i) ⬝ table n (fun j => program n k j (c j))
  else passive n k i

theorem statesClosed {n k c} (h : ∀ i, Closed (c i)) {i} (a : i < n+2) :
    Closed (state n k c i) := by
  unfold state
  split
  · rename_i l
    exact ⟨safe l _ (h _),tableScope (fun j b => safe b _ (h j))⟩
  · exact passiveClosed a _

theorem spare {n k c i} (a : n ≤ i) : state n k c i = passive n k i :=
  if_neg (Nat.not_lt.mpr a)

theorem jump {n k c i x j} (a : i < n) (h : Closed (c i))
    (d : c i ⬝ x ≈β markers (n+1) j) (b : j ≤ n) :
    state n k c i ⬝ x ≈β
      if j < n then state n k c j else passive n k i ⬝ x := by
  let ps := fun y => program n k y (c y)
  let z := table n ps
  let r := branch n k i z x
  rw [state,if_pos a]
  apply Conv.trans (run a k h z x)
  apply Conv.trans (feedEq (n:=n+1) (a:=r) (b:=r) d (fun _ _ => .refl _))
  have g := full (n+1) (v j) r
  rw [sub,slot (show j < n+1 by omega)] at g
  apply Conv.trans g
  by_cases l : j < n
  · simp only [r,branch,state,if_pos l]
    exact (dispatch n ps j l).app (.refl _)
  · simp only [r,branch,if_neg l]
    exact .refl _

/-- All transitions on the indicated finite domain. The control n is
reserved for the passive response. -/
def Implements (n : Nat) (next : Nat → T → Nat) (s : Env) :=
  ∀ i, i < n → ∀ t, Pattern n 0 t → depth t ≤ n → next i t < n →
    s i ⬝ sub s t ≈β s (next i t)

theorem realize (n : Nat) (next : Nat → T → Nat) :
    ∃ s : Env, (∀ i, i < n → Closed (s i)) ∧
      (∀ i j, i < n → j < n → s i ≈β s j → i = j) ∧ Implements n next s := by
  classical
  let k := space n n
  let dest (i : Nat) (t : T) := if Scope n t ∧ next i t < n then next i t else n
  have bound (i t) : dest i t ≤ n := by unfold dest; split <;> omega
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice fun i =>
    discriminate n n n k (Nat.le_refl _) (fun t => markers (n+1) (dest i t))
      (fun t => selectorClosed (Nat.lt_succ_of_le (bound i t)))
  let s := state n k c
  have read {i t x} (hi : i < n) (f : Family n k n n t x) :
      s i ⬝ x ≈β if dest i t < n then s (dest i t) else passive n k i ⬝ x :=
    jump hi (hc i).1 ((hc i).2 _ _ f) (bound _ _)
  have bare (i) (hi : i < n+2) (j) (l : n ≤ j) (u : j < n+2) :
      s i ⬝ passive n k j ≈β passive n k i ⬝ passive n k j := by
    by_cases a : i < n
    · have f : Family n k n n (v j) (passive n k j) :=
        ⟨trivial,trivial,Nat.zero_le _,Nat.zero_le _,.atom _ _ u (fun _ _ _ => .refl _)⟩
      have d : dest i (v j) = n := if_neg (fun g => Nat.not_lt_of_ge l g.1)
      simpa only [d,if_neg (Nat.lt_irrefl n)] using read a f
    · rw [show s i = passive n k i from spare (by omega)]
      exact .refl _
  have view (t) (ht : Pattern n 0 t) (e : depth t ≤ n) : Family n k n n t (sub s t) := by
    refine ⟨ht.2.1,ht.2.2.1,Nat.le_trans (bounded _).1 e,e,?_⟩
    apply ground ht (fun _ l _ => spare l) bare
    intro i hi u hu nf ef out seen
    have de : depth u ≤ n := by omega
    have f : Family n k n n u (sub s u) := ⟨nf,ef,Nat.le_trans (bounded _).1 de,de,seen⟩
    have d : dest i u = n := if_neg (fun g => out g.1)
    simpa only [d,if_neg (Nat.lt_irrefl n)] using read hi f
  refine ⟨s,fun i hi => statesClosed (fun j => (hc j).1) (by omega),?_,?_⟩
  · intro i j hi hj e
    let out := fun i => markers (n+2) i
    have sep := discriminate n 0 0 k (by exact Nat.zero_le _)
    obtain ⟨w,_,hw⟩ := sep (fun t => match t with
      | v i => if i < n+2 then out i else ident
      | _ => ident) (by
        intro t
        cases t with
        | v i =>
          by_cases h : i < n+2
          · simpa only [if_pos h] using (show Closed (out i) from selectorClosed h)
          · simp [h,Closed,ident]
        | lam | ap => simp [Closed,ident])
    have test (i) (l : i < n) : w ⬝ s i ≈β out i := by
      have u : i < n+2 := by omega
      have f : Family n k 0 0 (v i) (s i) :=
        ⟨trivial,trivial,Nat.le_refl _,Nat.le_refl _,.atom _ _ u (bare _ u)⟩
      simpa only [if_pos u] using hw _ _ f
    have a : i < n+2 := by omega
    have b : j < n+2 := by omega
    exact (selectors (n+2)).distinct i j a b
      (uniqueNF ((selectors _).nf _ a) ((selectors _).nf _ b)
        ((test i hi).symm.trans (((Conv.refl w).app e).trans (test j hj))))
  · intro i hi t ht e l
    have d : dest i t = next i t := if_pos ⟨by simpa only [Nat.zero_add] using ht.1,l⟩
    simpa only [d,if_pos l] using read hi (view t ht e)

end FrontierResearch.Machine
