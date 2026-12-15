import FrontierResearch.SimpleGeneral.Displays

/-! Two fresh names under any number of binders. In a trial they are
replaced by the auxiliary tester and a rigid data tag. -/
namespace FrontierResearch.SimpleGeneral
open T Trace Rows Plotkin Hierarchy
local infixl:72 " ⬝ " => T.ap

open Hierarchy.Layer
open Hierarchy.Quotient (rigidTag notLoopApp)

variable {d : Reader} {i j k n : Nat} {p q x y : T}

def plug (k : Nat) (x y : T) := under k (push y (one x))
def trial (d : Reader) (k j : Nat) := plug k (tester d.h) (tag j)

theorem plugLocal (a : n < k) (x y) : plug k x y n = v n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n => exact congrArg (ren Nat.succ) (ih (by omega))

theorem plugData (k x y) : plug k x y k = over k y := by
  induction k with
  | zero => exact (overZero _).symm
  | succ k ih => exact (congrArg wk ih).trans (overSucc k _)

theorem plugOp (k x y) : plug k x y (k+1) = over k x := by
  induction k with
  | zero => exact (overZero _).symm
  | succ k ih => exact (congrArg wk ih).trans (overSucc k _)

theorem plugOuter (k i x y) : plug k x y (i+2+k) = v (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg wk ih

theorem plugCases (n k : Nat) :
    n < k ∨ n = k ∨ n = k+1 ∨ ∃ i, n = i+2+k := by
  by_cases h : k+1 < n
  · exact .inr (.inr (.inr ⟨n-2-k,by omega⟩))
  · omega

theorem Reader.ct (d : Reader) : Closed (tester d.h) := by
  have t := Commands.substituted (n:=0) (σ:=fun _ => ident)
    (fun _ => DeedProbe.safeI.1) (tester d.h)
  rw [subTester,fixed d.ch] at t
  exact t

theorem trialOp (d : Reader) (k j) : trial d k j (k+1) = tester d.h := by
  rw [trial,plugOp,overClosed d.ct]

theorem trialData (d : Reader) (k j) : trial d k j k = tag j := by
  rw [trial,plugData,overClosed (tagClosed _)]

theorem tagEq (e : tag i ≈β tag j) : i = j := by
  have lab : labels 0 i ≈β labels 0 j := by simpa [labels] using e
  obtain ⟨_,_,_,l,r⟩ := lab
  exact (labelsTagged 0).2
    ((Candidate.frozenVar (labelsTagged 0) l).symm.trans (Candidate.frozenVar (labelsTagged 0) r))

theorem trialName (d : Reader) (j) (h : n ≠ k+1) :
    Rigid (trial d k j n) := by
  rcases plugCases n k with l|rfl|e|⟨i,rfl⟩
  · rw [trial,plugLocal l]; exact rigidVar _
  · rw [trialData]; exact rigidTag _
  · contradiction
  · rw [trial,plugOuter]; exact rigidVar _

/-- The syntactic head x itself is the sole exception. Its first
application has the rigid tag J₁, so further applications cancel. -/
theorem Mark.trialRigid (a : Mark d n p q) (b : k+1 < n) (h : Head p)
    (m : p ≠ v (k+1)) (j) : Rigid (sub (trial d k j) p) := by
  induction a with
  | name => exact trialName d j (fun e => m (congrArg v e))
  | signal | use => exact rigidApp (trialName d j (Nat.ne_of_gt b)) _
  | abs => exact (h _ rfl).elim
  | @app _ f _ t _ _ l _ ih =>
    by_cases e : f = v (k+1)
    · rw [e,sub,sub,trialOp]
      exact fun _ g => rigidApp (rigidTag 1) _ _ ((testAt ..).symm.trans g)
    · exact rigidApp (ih b l e) _
  | node => rw [subCall]; exact d.rigid _ _ _ _

/-- Data in the packet may mention local names and the distinguished
datum, but cannot refer to the tester or any surrounding context. -/
def Plain (k : Nat) (t : T) := Scope (k+1) t ∧ Normal t

theorem Plain.rigid (a : Plain k p) (h : Head p) (d : Reader) (j) :
    Rigid (sub (trial d k j) p) := by
  induction p with
  | v n => exact trialName d j (Nat.ne_of_lt a.1)
  | ap _ _ ih => exact rigidApp (ih ⟨a.1.1,a.2.2.1⟩ a.2.1) _
  | lam => exact (h _ rfl).elim

theorem Plain.noLoop (a : Plain k p) (d : Reader) (j) :
    ¬ sub (trial d k j) p ≈β loop := by
  intro e
  cases p with
  | v n =>
    have b : n < k+1 := a.1
    by_cases c : n < k
    · rw [sub,trial,plugLocal c] at e
      exact Reuse.closedVar (tagClosed 0).1 rigidLoop e.symm
    · rw [show n = k by omega,sub,trialData] at e
      exact notLoopApp rigidLoop e
  | ap f _ =>
    have l : Plain k f := ⟨a.1.1,a.2.2.1⟩
    exact notLoopApp (l.rigid a.2.1 d j) e
  | lam => exact rigidLoop _ e.symm

theorem Plain.noTag (a : Plain k p) (l : i < j) (d : Reader) :
    ¬ sub (trial d k j) p ≈β tag i := by
  intro e
  cases p with
  | v n =>
    have b : n < k+1 := a.1
    by_cases c : n < k
    · rw [sub,trial,plugLocal c] at e
      exact Reuse.appVar rigidLoop e.symm
    · rw [show n = k by omega,sub,trialData] at e
      exact (Nat.ne_of_gt l) (tagEq e)
  | ap f _ =>
    have m : Plain k f := ⟨a.1.1,a.2.2.1⟩
    exact m.noLoop d j (cancel (m.rigid a.2.1 d j) rigidLoop e).1
  | lam => exact rigidTag _ _ e.symm

theorem Plain.app (a : Plain k p) (r : Rigid x) (b₀ : ¬ x ≈β loop)
    (e : sub (trial d k j) p ≈β x ⬝ y) :
    ∃ f t, p = f ⬝ t ∧ Plain k f ∧ Plain k t ∧
      sub (trial d k j) f ≈β x ∧ sub (trial d k j) t ≈β y := by
  cases p with
  | v n =>
    have b : n < k+1 := a.1
    by_cases c : n < k
    · rw [sub,trial,plugLocal c] at e
      exact (Reuse.appVar r e.symm).elim
    · rw [show n = k by omega,sub,trialData] at e
      exact (b₀ (cancel r rigidLoop e.symm).1).elim
  | ap f t =>
    have m : Plain k f := ⟨a.1.1,a.2.2.1⟩
    exact ⟨f,t,rfl,m,⟨a.1.2,a.2.2.2⟩,cancel (m.rigid a.2.1 d j) r e⟩
  | lam => exact (rigidApp r y _ e.symm).elim

theorem noLoopName (i) : ¬ v i ≈β loop :=
  fun e => Reuse.closedVar (tagClosed 0).1 rigidLoop e.symm

theorem Mark.trialNoLoop (a : Mark d n p q) (b : k+1 < n) (j) :
    ¬ sub (trial d k j) p ≈β loop := by
  intro e
  cases a with
  | @name _ t _ =>
    rcases plugCases t k with l|rfl|rfl|⟨i,rfl⟩
    · rw [sub,trial,plugLocal l] at e; exact noLoopName _ e
    · rw [sub,trialData] at e; exact notLoopApp rigidLoop e
    · rw [sub,trialOp] at e; exact rigidLoop _ e.symm
    · rw [sub,trial,plugOuter] at e; exact noLoopName _ e
  | signal | use => exact notLoopApp (trialName d j (Nat.ne_of_gt b)) e
  | abs => exact rigidLoop _ e.symm
  | @app _ f _ _ _ h l _ =>
    by_cases g : f = v (k+1)
    · rw [g,sub,sub,trialOp] at e
      exact notLoopApp (rigidTag 1) ((testAt ..).symm.trans e)
    · exact notLoopApp (h.trialRigid b l g j) e
  | node =>
    rw [subCall] at e
    obtain ⟨_,g⟩ := d.tagAt _ _ _ _
    exact notLoopApp (rigidTag 0) (g.symm.trans e)

theorem Plain.noNode (a : Plain k p) (l : i < j)
    (e : sub (trial d k j) p ≈β tag i ⬝ y) : False := by
  obtain ⟨_,_,_,h,_,g,_⟩ := a.app (rigidTag _) (notLoopApp rigidLoop) e
  exact h.noTag l d g

theorem Plain.abs (a : Plain k p) (e : sub (trial d k j) p ≈β lam y) :
    ∃ t, p = lam t ∧ Plain (k+1) t ∧ sub (trial d (k+1) j) t ≈β y := by
  cases p with
  | v => exact (a.rigid (headV _) d j _ e).elim
  | ap => exact (a.rigid (headAp _ _) d j _ e).elim
  | lam t => exact ⟨_,rfl,a,(wrap_iff 1 _ _).mp e⟩

theorem Plain.var (a : Plain k p) (e : sub (trial d k j) p ≈β v i) :
    p = v i ∧ i < k := by
  cases p with
  | v m =>
    have b : m < k+1 := a.1
    by_cases c : m < k
    · rw [sub,trial,plugLocal c] at e
      have f := uniqueNF (p:=v m) (q:=v i) trivial trivial e
      exact ⟨f,v.inj f ▸ c⟩
    · rw [show m = k by omega,sub,trialData] at e
      exact (Reuse.appVar rigidLoop e).elim
  | ap f t =>
    have m : Plain k f := ⟨a.1.1,a.2.2.1⟩
    exact (Reuse.appVar (m.rigid a.2.1 d j) e).elim
  | lam => exact (rigidVar _ _ e.symm).elim

theorem Plain.tagName (a : Plain k p) (e : sub (trial d k j) p ≈β tag i) :
    p = v k := by
  cases p with
  | v n =>
    have b : n < k+1 := a.1
    by_cases c : n < k
    · rw [sub,trial,plugLocal c] at e
      exact (Reuse.appVar rigidLoop e.symm).elim
    · rw [show n = k by omega]
  | ap f _ =>
    have m : Plain k f := ⟨a.1.1,a.2.2.1⟩
    exact (m.noLoop d j (cancel (m.rigid a.2.1 d j) rigidLoop e).1).elim
  | lam => exact (rigidTag _ _ e.symm).elim

theorem Plain.name (a : Plain k p) (l : 1 < j)
    (e : sub (trial d k j) p ≈β trial d k i n) : p = v n ∧ n ≤ k := by
  rcases plugCases n k with b|rfl|rfl|⟨m,rfl⟩
  · rw [show trial d k i n = v n from plugLocal b _ _] at e
    exact ⟨(a.var e).1,Nat.le_of_lt b⟩
  · rw [trialData] at e
    exact ⟨a.tagName e,Nat.le_refl _⟩
  · rw [trialOp] at e
    obtain ⟨_,_,g,t⟩ := a.abs e
    exact (g.noNode l t).elim
  · rw [show trial d k i (m+2+k) = v (m+k) from plugOuter ..] at e
    have f := (a.var e).2
    omega

end FrontierResearch.SimpleGeneral
