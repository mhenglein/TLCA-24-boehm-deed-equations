import FrontierResearch.Hierarchy.PointRecur

/-! An isolated redex, its return path, and its optional output. -/
namespace FrontierResearch.Hierarchy.Permanent
open T Rows Plotkin Trace Interpolate DeedProbe
local infixl:72 " ⬝ " => T.ap

variable {n : Nat} {p q r t u : T}

theorem reveal {s : Env} {d} (a : sub s d = ident) (t) :
    Par (sub s (Universal.compile d t)) (sub s t) := by
  induction t generalizing s d with
  | v => exact idle _
  | lam _ ih =>
    apply Par.abs
    apply ih
    rw [throughWk,a]
    rfl
  | ap _ _ l r =>
    simp only [Universal.compile,sub,a]
    exact .app (.beta (.var 0) (l a)) (.beta (.var 0) (r a))

theorem literalDelay (c : Closed t) : Run 3 (ident ⬝ delay t ⬝ ident) t := by
  have h := reveal (s:=one ident) (d:=v 0) rfl t
  rw [fixed c] at h
  exact .step (.app (.beta (.var 0) (idle _)) (idle _))
    (.step (.beta (idle _) (idle _)) (.step h .nil))

def jump := lam (lam (v 0 ⬝ v 0))
def gen (t : T) := lam (lam (v 0 ⬝ jump ⬝ (v 0 ⬝ delay t ⬝ v 0) ⬝ v 1 ⬝ v 0))
def cycle (t) := gen t ⬝ gen t ⬝ ident
def mid (t) := lam (v 0 ⬝ jump ⬝ (v 0 ⬝ delay t ⬝ v 0) ⬝ gen t ⬝ v 0)
def state (t d) := ident ⬝ jump ⬝ d ⬝ gen t ⬝ ident

theorem genClosed (c : Closed t) : Closed (gen t) := by
  simp [Closed,gen,jump,bigger (delaySafe c).1]

theorem genNormal (c : Closed t) : Normal (gen t) := by
  simp [gen,jump,Head,(delaySafe c).2.1]

def genBody (t) := lam (v 0 ⬝ jump ⬝ (v 0 ⬝ delay t ⬝ v 0) ⬝ v 1 ⬝ v 0)

theorem genStep (c : Closed t) : sub (one (gen t)) (genBody t) = mid t := by
  simp only [genBody,mid,sub,fixed (delaySafe c).1,
    fixed (show Closed jump by simp [Closed,jump]),ext,one,fixedRen (genClosed c)]

theorem openGen (c : Closed t) : Par (gen t ⬝ gen t) (mid t) := by
  rw [← genStep c]
  exact .beta (idle _) (idle _)

theorem depart (c : Closed t) : Par (cycle t) (mid t ⬝ ident) :=
  .app (openGen c) (idle _)

theorem visit (c : Closed t) : Par (mid t ⬝ ident) (state t (ident ⬝ delay t ⬝ ident)) := by
  have h : ∀ p, Par (lam p ⬝ ident) (sub (one ident) p) := fun _ => .beta (idle _) (idle _)
  have k := h (v 0 ⬝ jump ⬝ (v 0 ⬝ delay t ⬝ v 0) ⬝ gen t ⬝ v 0)
  simp only [sub,one,fixed (delaySafe c).1,fixed (genClosed c),
    fixed (show Closed jump by simp [Closed,jump])] at k
  exact k

theorem returnPath (c : Closed t) : Run 4 (mid t ⬝ ident) (cycle t) := by
  refine .step (visit c) ?_
  exact .step (.app (.app (.app (.beta (.var 0) (idle _)) (idle _)) (idle _)) (idle _))
    (.step (.app (.app (.beta (idle _) (idle _)) (idle _)) (idle _))
      (.step (.app (.beta (idle _) (idle _)) (idle _)) .nil))

theorem output (c : Closed t) : Run 5 (cycle t) (state t t) :=
  .step (depart c) (.step (visit c) ((literalDelay c).map (state t) fun j =>
    .app (.app (.app (idle _) j) (idle _)) (idle _)))

theorem progress (c : Closed t) (j : Par (cycle t) q) : ∃ k, Run k q (cycle t) := by
  cases j with
  | app a b =>
    rw [still (p:=ident) trivial b]
    cases a with
    | app g h =>
      rw [still (genNormal c) g,still (genNormal c) h]
      exact ⟨_,.nil⟩
    | beta g h =>
      rw [still (genNormal c) h]
      have same := still (p:=genBody t) (genNormal c) g
      rw [same,genStep c]
      exact ⟨_,returnPath c⟩

theorem returns (c : Closed t) (h : Run n (cycle t) q) : ∃ k, Run k q (cycle t) := by
  induction n generalizing q with
  | zero => cases h; exact ⟨_,.nil⟩
  | succ n ih =>
    cases h with
    | step a b =>
      obtain ⟨_,j⟩ := progress c a
      obtain ⟨_,g,k⟩ := grid b j
      obtain ⟨_,m⟩ := ih k
      exact ⟨_,g.cat m⟩

end FrontierResearch.Hierarchy.Permanent
