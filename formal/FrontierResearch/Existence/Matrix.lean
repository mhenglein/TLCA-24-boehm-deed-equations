import FrontierResearch.Existence.Count
import FrontierResearch.ProbeLimits

/-! One row per coordinate, one column for every bit vector.
All binders occur. The final argument blocks an outer η-redex. -/
namespace FrontierResearch.Existence
open T Plotkin Rows Diagram Probe Universal
local infixl:72 " ⬝ " => T.ap

def value (a : Nat) : Env := fun i => if a.testBit i then ident else konst
def vector (N a : Nat) := table N (value a)

theorem vectorSafe (N a) : Probe.Safe (vector N a) := by
  have ve i : Closed (value a i) ∧ Normal (value a i) ∧ etaCount (value a i) = 0 := by
    unfold value
    split <;> simp [Closed,ident,konst,rootEta]
  have aux (k : Nat) {p} (np : Neutral p) (z : etaCount p = 0) (r : rootEta p = 0) :
      let q := feed k p (value a)
      Neutral q ∧ etaCount q = 0 ∧ rootEta q = 0 := by
    induction k generalizing p with
    | zero => exact ⟨np,z,r⟩
    | succ k ih =>
      apply ih (p:=p ⬝ value a k) ⟨by simp [Head],np.1,np.2,(ve k).2.1⟩
      · simp only [etaCount,z,(ve k).2.2,Nat.add_zero]
      · unfold value
        split <;> rfl
  refine ⟨tableScope (fun i _ => (ve i).1),?_⟩
  unfold vector table
  rw [show (fun i => ren Nat.succ (value a i)) = value a from
    funext fun i => fixedRen (ve i).1 _]
  obtain ⟨n,h,t⟩ := aux N (p:=v 0) (by simp [Neutral,Head]) rfl rfl
  exact ⟨n.2,(countZero _).mp (by rw [etaCount,h,t])⟩

def frame (n : Nat) (p q : T) := spine n ⬝ p ⬝ q ⬝ v (n+1)
def lhs (n N i) := frame n (v (n+1)) (v (n+1) ⬝ markers N i)
def rhs (n N a) := frame n (vector N a) ident

def Domain (m : Nat) (p : T) := CleanInput m p ∧ ∀ i, i < m → Occurs i p

theorem frameInput {n p q} (hp : Scope (n+2) p) (hq : Scope (n+2) q)
    (np : Normal p) (nq : Normal q) (zp : etaCount p = 0) (zq : etaCount q = 0) :
    Domain (n+2) (frame n p q) := by
  have s := spineInput n
  refine ⟨⟨⟨⟨⟨⟨s.1,hp⟩,hq⟩,by simp⟩,by simp [frame,Head],by simp [Head],
    ⟨by simp [Head],⟨s.2.1,s.2.2,np⟩,nq⟩,trivial⟩,?_⟩,?_⟩
  · apply (countZero _).mp
    rw [countWrap (by rfl)]
    simp [frame,countSpine,zp,zq]
  · intro i hi
    by_cases h : i ≤ n
    · exact .inl (.inl (.inl (spineUses h)))
    · exact .inr (show i = n+1 by omega)

theorem lhsInput (n) {N i} (hi : i < N) : Domain (n+2) (lhs n N i) := by
  apply frameInput (n:=n) (p:=v (n+1)) (q:=v (n+1) ⬝ markers N i) (by simp) ⟨by simp,bigger (selectorClosed hi) _⟩ trivial
    ⟨by simp [Head],trivial,(selectors N).nf i hi⟩ rfl
  simp only [etaCount,markers,countWrap (t:=v i) (by rfl),Nat.zero_add]

theorem rhsInput (n N a) : Domain (n+2) (rhs n N a) := by
  have t := vectorSafe N a
  exact frameInput (bigger t.1 _) (by simp [ident]) t.2.1 trivial
    ((countZero _).mpr t.2.2) rfl

def Original (m : Nat) (p q x : T) := Solves (wrap m p) (wrap m q) x
def HasSolution (m : Nat) (p q : T) := ∃ x, Closed x ∧ Original m p q x

theorem lookup (n) {N i} (hi : i < N) (a) {x} (hx : Closed x) :
    Original (n+2) (lhs n N i) (rhs n N a) x ↔ x ≈β vector N a ∧ a.testBit i = true := by
  have r := spineRigid (n:=n) (s:=row (n+1) x) (by
    rw [tail (by omega)]; exact rigidVar _)
  unfold Original lhs rhs frame
  rw [originalRow]
  simp only [sub,first hx,fixed (selectorClosed hi),fixed (vectorSafe N a).1,
    show sub (row (n+1) x) ident = ident from rfl]
  have hit : vector N a ⬝ markers N i ≈β value a i := dispatch N (value a) i hi
  constructor
  · intro e
    obtain ⟨l,_⟩ := cancel (rigidApp (rigidApp r _) _) (rigidApp (rigidApp r _) _) e
    obtain ⟨b,t⟩ := cancel (rigidApp r _) (rigidApp r _) l
    have eq := (cancel r r b).2
    have u := hit.symm.trans ((eq.symm.app (.refl _)).trans t)
    refine ⟨eq,?_⟩
    cases h : a.testBit i with
    | false =>
      simp only [value,h, Bool.false_eq_true, ↓reduceIte] at u
      cases uniqueNF (by trivial) (by trivial) u
    | true => rfl
  · rintro ⟨eq,h⟩
    have u : x ⬝ markers N i ≈β ident := by
      simpa only [value,h,↓reduceIte] using (eq.app (.refl _)).trans hit
    exact (((Conv.refl _).app eq).app u).app (.refl _)

end FrontierResearch.Existence
