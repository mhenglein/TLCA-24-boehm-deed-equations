import FrontierResearch.Hierarchy.PointContexts
import FrontierResearch.Hierarchy.Bounds

/-! The quantifier pattern and a reduction from totality for the
necessary condition, already with a very small family of contexts. -/
namespace FrontierResearch.Hierarchy.Contexts
open T Rows Plotkin Trace Candidate Interpolate Semi Program
local infixl:72 " ⬝ " => T.ap

/-- Scope, normality and a finite script suffice to validate a side. -/
def Admits (t r : T) (s : Script) :=
  Scope 3 t ∧ Passive 4 0 r ∧
    joinTest r (eval t (v 3) (call (v 2) (v 0)) (v 1)) s = true

def ofScript {t r s} (h : Admits t r s) : Template :=
  ⟨t,r,h.1,h.2.1,(joined ..).mpr ⟨s,h.2.2⟩⟩

/-- It suffices to consider normal bodies with k only as data. -/
def Simple (x) := ∀ t u, Passive 3 1 t → Passive 3 1 u →
    eval t x (eta (v 0)) (v 0 ⬝ ident) ≈β eval u x (eta (v 0)) (v 0 ⬝ ident) →
    eval t x (eta (v 0)) (v 1) ≈β eval u x (eta (v 0)) (v 1)

def simpleBody (d : Template) := probe d (v 2) (v 1) (v 0)

theorem simpleSafe (d : Template) : Passive 3 1 (simpleBody d) := by
  have a : Input 3 (v 2) := by simp [Input,Neutral,Head]
  have b : Coupled.Data 3 (v 0) := ⟨by simp,trivial⟩
  have p := probeValid d a (h:=v 1) ⟨by simp,trivial⟩ b
  refine ⟨p.1,p.2,?_⟩
  rw [simpleBody,probeSub]
  exact (probeValid d a (h:=ident) ⟨by simp [ident],trivial⟩ b).2

theorem simpleAt {x} (cx : Closed x) (d e : Template) (k p) :
    eval (simpleBody d) x k p ≈β eval (simpleBody e) x k p ↔
    Same d e x (Exposure.funPart k) (Exposure.argPart p) := by
  rw [eval,eval,simpleBody,simpleBody,probeSub,probeSub]
  exact probeIff cx ..

theorem simpleIff {x} (cx : Closed x) : Pass x ↔ Simple x := by
  constructor
  · intro h t u a b
    exact (h (passiveTemplate a) (passiveTemplate b)).mp
  · intro h d e
    refine ⟨?_,specialize cx⟩
    intro law
    have l : eta (v 0) ⬝ ident ≈β v 0 ⬝ ident := (Par.beta (idle _) (idle _)).conv
    have bad : ¬ eta (v 0) ⬝ ident ≈β v 1 := by
      intro f
      cases uniqueNF (by simp [Head,ident]) (show Normal (v 1) from trivial) (l.symm.trans f)
    have y := h _ _ (simpleSafe d) (simpleSafe e)
      ((simpleAt cx d e ..).mpr (diagonal cx law _ _ l))
    exact separate cx bad ((simpleAt cx d e ..).mp y)

theorem bounded (x) :
    Pass x ↔ ∀ t r s u q l, Admits t r s → Admits u q l →
      ∀ j, ∃ k, Hierarchy.valid (eval t x (eta (v 0)) (v 0 ⬝ ident))
        (eval u x (eta (v 0)) (v 0 ⬝ ident))
        (eval t x (eta (v 0)) (v 1)) (eval u x (eta (v 0)) (v 1)) j k := by
  simp only [← validIff,sameIff]
  constructor
  · intro h t r s u q l a b
    exact h (ofScript a) (ofScript b)
  · intro h d e
    obtain ⟨s,hs⟩ := (joined ..).mp d.proof
    obtain ⟨l,hl⟩ := (joined ..).mp e.proof
    exact h _ _ s _ _ l ⟨d.scope,d.safe,hs⟩ ⟨e.scope,e.safe,hl⟩

def left (i : Nat) := pad (v 2) i ⬝ v 1
def right (i : Nat) := pad (v 2) i ⬝ lam (v 1)

theorem passive (i) : Passive 3 1 (left i) ∧ Passive 3 1 (right i) := by
  obtain ⟨s,h,g⟩ := (padInput 2 i).1
  simp [Passive,left,right,subPad,put,s,g,Head,ident,ext]
  exact h

/-- Retain just the equations a[I,...,I] k = a[I,...,I] (λ_.p). -/
def Narrow (x) := ∀ i, Diag (passiveTemplate (passive i).1) (passiveTemplate (passive i).2) x ↔
    Free (passiveTemplate (passive i).1) (passiveTemplate (passive i).2) x

theorem narrow {x} (h : Pass x) : Narrow x := fun _ => h _ _

theorem compare {x i j} (r : Rigid j) (e : pad x i ≈β reader j) (p) :
    Same (passiveTemplate (passive i).1) (passiveTemplate (passive i).2) x (eta (v 0)) p ↔
      v 0 ⬝ ident ≈β p := by
  have l : eval (left i) x (eta (v 0)) p ≈β j ⬝ (v 0 ⬝ ident) := by
    rw [eval,left,sub,subPad]
    apply Conv.trans (e.app (.refl (eta (v 0))))
    apply Conv.trans (readerApp ..)
    exact (Conv.refl _).app (Par.beta (idle _) (idle _)).conv
  have y : eval (right i) x (eta (v 0)) p ≈β j ⬝ p := by
    rw [eval,right,sub,subPad]
    apply Conv.trans (e.app (.refl (lam (wk p))))
    apply Conv.trans (readerApp ..)
    apply (Conv.refl _).app
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [dropWk]
    exact .refl _
  exact (changeSides l y).trans ⟨fun h => (cancel r r h).2,fun h => (Conv.refl _).app h⟩

theorem narrowFailure {x i j} (r : Rigid j) (e : pad x i ≈β reader j) : ¬ Narrow x := by
  intro a
  have eq := (compare r e (v 1)).mp ((a i).mp ((compare r e _).mpr (.refl _)))
  have f := eq.inst (push (v 0) (one ident))
  exact rigidApp (rigidVar 0) ident _ f

theorem testIff {z P} (t : Tests z P) :
    (Pass (state z 0) ↔ ∀ i, P i) ∧ (Narrow (state z 0) ↔ ∀ i, P i) := by
  have y : (∀ i, P i) → Pass (state z 0) :=
    fun h => twoTests (selectors 2) (stateClosed t.closed _) ((pointIff (selectors 2) t).mpr h)
  have n : Narrow (state z 0) → ∀ i, P i := by
    intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨_,_,_,r,e⟩ := dichotomy t no
    exact narrowFailure r e h
  exact ⟨⟨fun h => n (narrow h),y⟩,⟨n,fun h => narrow (y h)⟩⟩

theorem reduction {f : Matrix} (p : Prim f) :
    ∃ x : Nat → T, Maps x ∧ ∀ e, Closed (x e) ∧
      (Pass (x e) ↔ Total f e) ∧ (Narrow (x e) ↔ Total f e) := by
  obtain ⟨u,g,t⟩ := toTests p
  exact ⟨_,candidateMap.comp g,fun e => ⟨stateClosed (t e).closed _,testIff (t e)⟩⟩

/-- The use k p can be certified even though k is in operator position. -/
theorem permitted : ∃ d : Template, d.body = v 1 ⬝ v 0 := by
  let r := v 2 ⬝ v 1 ⬝ (v 1 ⬝ v 0 ⬝ v 1)
  have y : Passive 4 0 r := by simp [r,Passive,Head,put,ident]
  exact ⟨⟨v 1 ⬝ v 0,r,by simp,y,
    (Par.beta (idle (v 3 ⬝ v 0 ⬝ (v 0 ⬝ v 1 ⬝ v 0))) (idle (v 1))).conv.symm⟩,rfl⟩

/-- The tempting test k I = p is excluded by the normality requirement. -/
theorem forbidden (d : Template) : d.body ≠ v 1 ⬝ ident := by
  intro h
  have g := d.proof
  rw [h] at g
  let r := v 2 ⬝ ident ⬝ (v 0 ⬝ ident)
  have e : eval (v 1 ⬝ ident) (v 3) (call (v 2) (v 0)) (v 1) ≈β r := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    exact (Conv.refl _).app ((identity _).app (.refl _))
  have z := uniqueNF d.safe.2.1 (show Normal r by simp [r,Head,ident]) (g.trans e)
  have n := d.safe.2.2
  rw [z] at n
  exact n.2.2.1 _ rfl

/-- Narrow is strictly weaker. At I every left comparison in its
antecedent fails. The passive equation a k I = p detects the failure. -/
theorem control : Narrow ident ∧ ¬ Pass ident := by
  have stuck (i) : ¬ Diag (passiveTemplate (passive i).1) (passiveTemplate (passive i).2) ident := by
    have fixedI : pad ident i ≈β ident := by
      induction i with
      | zero => exact .refl _
      | succ i ih => exact (ih.app (.refl _)).trans (identity _)
    intro y
    let p := v 0 ⬝ ident
    have l : eval (left i) ident (eta (v 0)) p ≈β eta (v 0) := by
      rw [eval,left,sub,subPad]
      exact (fixedI.app (.refl _)).trans (identity _)
    have r : eval (right i) ident (eta (v 0)) p ≈β lam (wk p) := by
      rw [eval,right,sub,subPad]
      exact (fixedI.app (.refl _)).trans (identity _)
    have e := (changeSides l r).mp y
    have f := uniqueNF (by simp [eta,wk,Head]) (by simp [p,wk,Head,ident]) e
    cases f
  refine ⟨fun i => iff_of_false (stuck i) (fun y => stuck i (specialize DeedProbe.safeI.1 y)),?_⟩
  have a : Passive 3 1 (v 2 ⬝ v 1 ⬝ ident) := by simp [Passive,Head,put,ident,ext]
  have b : Passive 3 1 (v 0) := by simp [Passive,put]
  have e : ident ⬝ eta (v 0) ⬝ ident ≈β v 0 ⬝ ident :=
    ((identity _).app (.refl _)).trans (Par.beta (idle _) (idle _)).conv
  intro h
  have w := e.symm.trans ((h (passiveTemplate a) (passiveTemplate b)).mp e)
  cases uniqueNF (p:=v 0 ⬝ ident) (q:=v 1) (by simp [Head,ident]) trivial w

end FrontierResearch.Hierarchy.Contexts
