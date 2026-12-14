import FrontierResearch.Hierarchy.Stages

/-! A finite string of arguments can expose a rigid reader. It
destroys point recovery and allows a clean body to forge the last tag. -/
namespace FrontierResearch.Hierarchy
open T Rows Candidate Diagram Plotkin Probe Universal
local infixl:72 " ⬝ " => T.ap

def pad (x : T) : Nat → T
  | 0 => x
  | j+1 => pad x j ⬝ ident

theorem padClosed {x} (h : Closed x) (k) : Closed (pad x k) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ⟨ih,by simp [ident]⟩

theorem subPad (s x j) : sub s (pad x j) = pad (sub s x) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pad,sub,ih]; rfl

theorem padInput (n k) :
    Input (n+1) (pad (v n) k) ∧ etaCount (pad (v n) k) = 0 := by
  induction k with
  | zero => exact ⟨by simp [pad,Input,Neutral,Head],rfl⟩
  | succ k ih =>
    obtain ⟨⟨s,h,g⟩,a⟩ := ih
    refine ⟨⟨⟨s,by simp [ident]⟩,by simp [pad,Head],h,g,trivial⟩,?_⟩
    rw [pad,etaCount,a]
    rfl

/-- Insert a neutral body into the first slot in both equations. -/
theorem downward {n c x y k} (hc : Markers (n+1) c) (cx : Closed x) (cy : Closed y)
    (e : pad x k ≈β y) (h : Point Closed (n+1) c x) : Point Closed (n+1) c y := by
  let s : Env := fun i => if i = n then pad (v n) k else v i
  have ok (i) (hi : i < n+1) : Input (n+1) (s i) := by
    unfold s
    split
    · exact (padInput ..).1
    · exact ⟨hi,by simp [Neutral,Head]⟩
  have shape {p} (a : Input (n+1) p) : Input (n+1) (sub s p) :=
    ⟨scopeSub a.1 (fun i j => (ok i j).1),subHead a.2.1 a.1 (fun i j => (ok i j).2),
      subNormal a.2.2 a.1 (fun i j => (ok i j).2)⟩
  have readAt {p} (a : Input (n+1) p) :
      sub (row n x) (sub s p) ≈β sub (row n y) p := by
    rw [subSub]
    apply subCongr a.1
    intro i hi
    by_cases eq : i = n
    · subst i
      simpa only [s,if_pos rfl,subPad,sub,first cx,first cy] using e
    · simp only [s,if_neg eq,sub,tail (show i < n by omega)]
      exact .refl _
  intro p q u w a b d g obs
  have all : Same (n+1) (sub s p) (sub s q) (sub s u) (sub s w) := by
    intro r
    have cl (i) (hi : i < n+1) : Closed (sub r.val (s i)) :=
      scopeSub (ok i hi).1 r.property
    simp only [subSub]
    exact (rows hc a b d g).mp obs ⟨_,cl⟩
  have j := h _ _ _ _ (shape a) (shape b) (shape d) (shape g)
    ((rows hc (shape a) (shape b) (shape d) (shape g)).mpr all)
  simp only [originalRow] at j ⊢
  exact (changeSides (readAt a) (readAt b)).symm.trans
    (j.trans (changeSides (readAt d) (readAt g)))

theorem pointFailure {n c x k j} (hc : Markers (n+2) c) (cx : Closed x)
    (cj : Closed j) (r : Rigid j) (e : pad x k ≈β reader j) :
    ¬ Point Closed (n+2) c x :=
  fun h => readerLoss hc cj (fun _ _ a => (cancel r r a).2)
    (downward hc cx (closedReader cj) e h)

def makeTag := lam (v 0 ⬝ delta ⬝ delta ⬝ ident)
def giveLast := lam (v 1)

theorem cleanExamples (n k) :
    CleanInput (n+2) (pad (v (n+1)) k ⬝ makeTag) ∧
    CleanInput (n+2) (pad (v (n+1)) k ⬝ giveLast) := by
  obtain ⟨⟨s,h,g⟩,z⟩ := padInput (n+1) k
  constructor
  · refine ⟨⟨⟨s,by simp [makeTag,delta,ident]⟩,by simp [Head],h,g,
      by simp [makeTag,delta,ident,Head]⟩,(countZero _).mp ?_⟩
    rw [countWrap (by rfl),etaCount,z]
    rfl
  · refine ⟨⟨⟨s,by simp [giveLast]⟩,by simp [Head],h,g,trivial⟩,(countZero _).mp ?_⟩
    rw [countWrap (by rfl),etaCount,z]
    rfl

theorem forge {n k x j} {s : Env} (e : pad x k ≈β reader j)
    (firstSlot : s (n+1) = x) :
    let f := pad (v (n+1)) k
    sub s (f ⬝ makeTag) ≈β sub s (f ⬝ giveLast) ↔ j ⬝ tag 0 ≈β j ⬝ s 0 := by
  have a : makeTag ⬝ ident ≈β tag 0 := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    exact (((identity delta).app (.refl _)).app (.refl _))
  have b : sub s giveLast ⬝ ident ≈β s 0 := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    change sub (one ident) (Trace.wk (s 0)) ≈β s 0
    rw [Trace.dropWk]
    exact .refl _
  have f : sub s (pad (v (n+1)) k) ≈β reader j := by
    rw [subPad,sub,firstSlot]
    exact e
  have m : Closed makeTag := by simp [Closed,makeTag,delta,ident]
  simp only [sub,fixed m]
  exact changeSides ((f.app (.refl _)).trans ((readerApp ..).trans ((Conv.refl _).app a)))
    ((f.app (.refl _)).trans ((readerApp ..).trans ((Conv.refl _).app b)))

end FrontierResearch.Hierarchy
