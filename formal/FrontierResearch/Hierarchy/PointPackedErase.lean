import FrontierResearch.Hierarchy.PointUniformErase
import FrontierResearch.Hierarchy.PointLaw

/-! One neutral equation on promised bodies expresses a finite
family of erasures at a rigid last reading. The two arms use
distinct local variables, so neither needs to normalize an
instance of a pattern after filling its active parameter. -/
namespace FrontierResearch.Hierarchy.Erasure
open T Rows Trace Plotkin
local infixl:72 " ⬝ " => T.ap

def Proper (l : List T) := ∀ p ∈ l, Scope 1 p ∧ Normal p

def arm (x p : T) := lam (lam (wk (wk x) ⬝ p))

def seq (a b : T) (f : T → T) : List T → T
  | [] => b
  | p :: l => seq a b f l ⬝ arm a (f p)

def side (n : Nat) (f : T → T) (l : List T) := seq (v (n+1)) (v 0) f l

variable {n d : Nat} {l : List T} {p a b x s : T} {c : Env}

theorem Proper.rest (h : Proper (p :: l)) : Proper l := fun t j => h t (.tail _ j)

theorem fits (j : Scope 1 p) (n) : Scope (n+2) p ∧ Scope (n+2) (wk p) := by
  constructor
  · rw [← Layer.overZero p]
    exact scopeRen j (fun _ h => by omega)
  · exact scopeRen j (fun _ h => by omega)

theorem valid (h : Proper l) (n) :
    Input (n+2) (side n id l) ∧ Input (n+2) (side n wk l) := by
  induction l with
  | nil => simp [Input,Neutral,side,seq,Head]
  | cons p l ih =>
    obtain ⟨u,w⟩ := ih h.rest
    obtain ⟨g,t⟩ := h p (.head _)
    have v (r) (e : Scope (n+4) r) (a : Normal r) :
        Scope (n+2) (arm (v (n+1)) r) ∧ Normal (arm (v (n+1)) r) := by
      simp [arm,wk,Head,a,e]
    obtain ⟨b,k⟩ := fits g (n+2)
    obtain ⟨f,o⟩ := v p b t
    obtain ⟨i,m⟩ := v (wk p) k (renNormal t _)
    exact ⟨⟨⟨u.1,f⟩,by simp [side,seq,Head],u.2.1,u.2.2,o⟩,
           ⟨⟨w.1,i⟩,by simp [side,seq,Head],w.2.1,w.2.2,m⟩⟩

theorem subArm (g : Scope 2 p) (a σ) : sub σ (arm a p) = arm (sub σ a) p := by
  have e : sub (ext (ext σ)) p = p := by
    exact (agree g (q:=v) (by intro i j; match i with
      | 0 | 1 => rfl
      | _+2 => omega)).trans (subId _)
  simp only [arm,sub,throughWk,e]

theorem instanceSide (h : Proper l) (n) (σ : Env) :
    sub σ (side n id l) = seq (σ (n+1)) (σ 0) id l ∧
    sub σ (side n wk l) = seq (σ (n+1)) (σ 0) wk l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons p l ih =>
    obtain ⟨j,k⟩ := fits (h p (.head _)).1 0
    obtain ⟨u,w⟩ := ih h.rest
    constructor
    · rw [side,seq,sub]
      exact congr (congrArg T.ap u) (subArm j _ _)
    · rw [side,seq,sub]
      exact congr (congrArg T.ap w) (subArm k _ _)

theorem armIff (cx : Closed x) (g : Scope 1 p) :
    arm x p ≈β arm x (wk p) ↔ Erases x p := by
  unfold arm wk
  rw [fixedRen cx,fixedRen cx]
  change wrap 2 _ ≈β wrap 2 _ ↔ _
  rw [wrap_iff]
  constructor
  · intro h
    have e := h.symm.inst (one ident)
    rw [sub,dropWk,sub,fixed cx] at e
    refine ⟨_,e,⟨cx,scopeSub g ?_⟩⟩
    intro i j
    have : i = 0 := by omega
    subst i
    simp [one,ident]
  · rintro ⟨_,e,j⟩
    have z := e.map wk (fun f => f.rename _)
    change wk x ⬝ wk p ≈β _ at z
    simp only [wk,fixedRen cx,fixedRen j] at z
    exact e.trans z.symm

theorem seqRigid (z : Rigid b) (x f l) : Rigid (seq x b f l) := by
  induction l with
  | nil => exact z
  | cons _ _ ih => exact rigidApp ih _

theorem cancelAll (cx : Closed x) (z : Rigid b) (g : Proper l) :
    seq x b id l ≈β seq x b wk l ↔ ∀ t ∈ l, Erases x t := by
  induction l with
  | nil => exact ⟨fun _ t j => (by cases j),fun _ => .refl _⟩
  | cons p l ih =>
    have f := armIff cx (g p (.head _)).1
    constructor
    · intro h t j
      obtain ⟨a,k⟩ := cancel (seqRigid z x id l) (seqRigid z x wk l) h
      cases j with
      | head => exact f.mp k
      | tail _ j => exact (ih g.rest).mp a t j
    · intro h
      exact ((ih g.rest).mpr (fun t j => h t (.tail _ j))).app (f.mpr (h p (.head _)))

theorem Cover.original (k : Cover d p l) (g : Proper l) (cx : Closed x) (n) :
    Solves (wrap (n+2) (side n id l)) (wrap (n+2) (side n wk l)) x ↔ Erases x p := by
  rw [Probe.originalRow,(instanceSide g _ _).1,(instanceSide g _ _).2,
    first cx,tail (show 0 < n+1 by omega),cancelAll cx (rigidVar 0) g,k.all cx]

theorem Cover.normalizedAt (k : Cover d p l) (g : Proper l)
    (hm : Markers (n+2) c) (cs : Closed s) (r : Rigid (s ⬝ c 0)) :
    Solves (normalized c (side n id l)) (normalized c (side n wk l)) s ↔
      Erases (s ⬝ c (n+1)) p := by
  have e : Closed (s ⬝ c (n+1)) := ⟨cs,hm.closed _ (by omega)⟩
  obtain ⟨a,b⟩ := valid g n
  rw [Universal.deedRow a b hm,(instanceSide g _ _).1,(instanceSide g _ _).2,
    cancelAll e r g,k.all e]

theorem Cover.rawAt (k : Cover d p l) (g : Proper l)
    (hm : Markers (n+2) c) (cs : Closed s) (r : Rigid (s ⬝ c 0)) :
    Enc (n+2) c (side n id l) (side n wk l) s ↔ Erases (s ⬝ c (n+1)) p :=
  (Diagram.codes hm (valid g n).1 (valid g n).2 s).trans (k.normalizedAt g hm cs r)

end FrontierResearch.Hierarchy.Erasure
