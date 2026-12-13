import FrontierResearch.Fixed
import FrontierResearch.Rows

namespace FrontierResearch.Eta
open T Plotkin Trace Sharp
local infixl:72 " ⬝ " => T.ap

/-- Only an expansion of a single variable could interfere with the inverse. -/
@[simp] def Clean : T → Prop
  | v _ => True
  | ap f a => Clean f ∧ Clean a
  | lam p => Clean p ∧ ∀ i, p ≠ v (i+1) ⬝ v 0

theorem clean {p} (h : EtaFree p) : Clean p := by
  induction p with
  | v => trivial
  | ap _ _ f a => exact ⟨f h.1,a h.2⟩
  | lam _ ih => exact ⟨ih h.1,fun i => h.2 (v i)⟩

def closeBinder : T → T
  | ap (v (i+1)) (v 0) => v i
  | p => lam p

def undo : T → T
  | v i => v i
  | ap f a => undo f ⬝ undo a
  | lam p => closeBinder (undo p)

theorem unchanged {p} (h : ∀ i, p ≠ v (i+1) ⬝ v 0) : closeBinder p = lam p := by
  unfold closeBinder
  split
  · exact (h _ rfl).elim
  · rfl

def Expands (s : Env) := ∀ i, s i = v i ∨ s i = eta (v i)

theorem Expands.lift {s} (h : Expands s) : Expands (ext s) := by
  intro i
  cases i with
  | zero => exact .inl rfl
  | succ i =>
    rcases h i with e|e <;> rw [ext,e]
    · exact .inl rfl
    · exact .inr rfl

/-- A neutral term in operator position consumes a newly inserted abstraction.
In all other positions, including below binders, keep the expansion. -/
theorem expand {p s} (h : Expands s) (np : Normal p) (cp : Clean p) :
    (∃ t, sub s p ≈β t ∧ Normal t ∧ undo t = p) ∧
    (Head p → ∃ t, Neutral t ∧ undo t = p ∧ ∀ x, sub s p ⬝ x ≈β t ⬝ x) := by
  induction p generalizing s with
  | v i =>
    rcases h i with e|e
    · rw [sub,e]
      exact ⟨⟨_,.refl _,trivial,rfl⟩,fun _ =>
        ⟨v i,⟨by simp [Head],trivial⟩,rfl,fun _ => .refl _⟩⟩
    · rw [sub,e]
      refine ⟨⟨_,.refl _,by simp [eta,wk,Head],rfl⟩,fun _ =>
        ⟨v i,⟨by simp [Head],trivial⟩,rfl,?_⟩⟩
      intro x
      exact (Par.beta (idle _) (idle _)).conv
  | lam _ ih =>
    obtain ⟨t,e,n,u⟩ := (ih h.lift np cp.1).1
    refine ⟨⟨_,e.abs,n,?_⟩,fun j => (j _ rfl).elim⟩
    rw [undo,u,unchanged cp.2]
  | ap op arg f a =>
    obtain ⟨t,nt,ut,j⟩ := (f h np.2.1 cp.1).2 np.1
    obtain ⟨w,e,n,u⟩ := (a h np.2.2 cp.2).1
    have eq := (j _).trans ((Conv.refl t).app e)
    have ok : Neutral (t ⬝ w) := ⟨by simp [Head],nt.1,nt.2,n⟩
    have back : undo (t ⬝ w) = op ⬝ arg := by rw [undo,ut,u]
    exact ⟨⟨_,eq,ok.2,back⟩,fun _ => ⟨_,ok,back,fun _ => eq.app (.refl _)⟩⟩

def tuple : Env := fun i => eta (labels 0 i)

theorem abstractions (i) : Closed (tuple i) ∧ ∃ p, tuple i = lam p :=
  ⟨⟨scopeRen (tagClosed _) (fun _ h => Nat.succ_lt_succ h),Nat.zero_lt_succ _⟩,_,rfl⟩

theorem separate {p q} (np : Normal p) (nq : Normal q) (cp : Clean p) (cq : Clean q) :
    sub tuple p ≈β sub tuple q ↔ p = q := by
  let s := fun i => eta (v i)
  have hs : Expands s := fun _ => .inr rfl
  obtain ⟨u,a,na,ua⟩ := (expand hs np cp).1
  obtain ⟨w,b,nb,ub⟩ := (expand hs nq cq).1
  have t (r) : sub (labels 0) (sub s r) = sub tuple r := by
    simp only [s,subSub,subEta,sub]
    rfl
  have j := oneTag (p:=sub s p) (q:=sub s q) ⟨_,a,na⟩ ⟨_,b,nb⟩ 0
  rw [t,t] at j
  refine ⟨fun e => ?_,fun e => by rw [e]; exact .refl _⟩
  have eq := uniqueNF na nb ((changeSides a b).mp (j.mpr e))
  exact ua.symm.trans ((congrArg undo eq).trans ub)

/-- Coincidence at all tuples of abstractions is already too strong.
This is about equality of terms, not equivalence of two equations. -/
theorem obstruction {p q} (np : Normal p) (nq : Normal q) (ep : EtaFree p) (eq : EtaFree q)
    (h : ∀ s : Env, (∀ i, Closed (s i) ∧ ∃ t, s i = lam t) → sub s p ≈β sub s q) :
    p = q :=
  (separate np nq (clean ep) (clean eq)).mp (h tuple abstractions)


/-- Negative control. Without Clean, the tuple identifies a variable with its
own eta expansion, though their beta normal forms are different. -/
theorem collision : sub tuple (v 0) ≈β sub tuple (eta (v 0)) ∧ ¬ (v 0 ≈β eta (v 0)) := by
  constructor
  · rw [subEta,sub]
    exact (Rows.etaLam _).symm
  · intro h
    have e := uniqueNF (p:=v 0) (q:=eta (v 0)) trivial (by simp [eta,wk,Head]) h
    contradiction

end FrontierResearch.Eta
