import FrontierResearch.SimpleGeneral.Pin
import FrontierResearch.SimpleGeneral.Build

/-! The two normal equations. Every prefix name is used. The second
binder appears both as the common head and as the tested argument. -/
namespace FrontierResearch.SimpleGeneral
open T Trace Rows Plotkin Hierarchy
local infixl:72 " ⬝ " => T.ap

open Candidate
def terminal (r : Bool) := if r then lam ident else ident
def version (e : Bool) (b) := if e then eta b else b
def guardSide (d : Reader) (a t) :=
  wrap 2 (call (wk (wk a)) (v 1) (callback d.h) (datum (wk (wk a))) t)

def body (d : Reader) (a b z t) :=
  b ⬝ guardSide d a t ⬝ call a z constant (lam ident) t

def input (d : Reader) (n : Nat) (e r : Bool) :=
  body d (v (n+1)) (Universal.spine n) (version e (v n)) (terminal r)

def Bit (d : Reader) (a b z) :=
  body d a b z ident ≈β body d a b z (lam ident)

variable {d : Reader} {a b x y : T} {n : Nat} {c : Env}

theorem valid (d : Reader) (n : Nat) (e r) : Input (n+2) (input d n e r) := by
  have b := Universal.spineInput n
  have ch : Scope (n+2+1+1+1+1+1) d.h := bigger d.ch _
  cases e <;> cases r <;>
    simp [input,body,guardSide,call,terminal,constant,callback,datum,target,pack,
      payload,pair,Input,Neutral,Head,version,eta,ident,wk,up,fixedRen d.ch,ch,d.nh,b.1,b.2.2] <;>
      exact b.2.1

theorem subInput (d : Reader) (σ n e r) :
    sub σ (input d n e r) = body d (σ (n+1)) (sub σ (Universal.spine n)) (version e (σ n)) (terminal r) := by
  cases e <;> cases r <;>
    simp only [input,body,guardSide,wrap,call,datum,callback,subPack,target,subPair,
      sub,throughWk,fixed d.ch,version,terminal] <;> rfl

theorem strip (d : Reader) (ca : Closed a) (r : Rigid b) (z) :
    Bit d a b z ↔ Guard d a ∧ Swaps a z constant (lam ident) := by
  have g : guardSide d a ident ≈β guardSide d a (lam ident) ↔ Guard d a := by
    rw [guardSide,guardSide,wrap_iff]
    simp only [wk,fixedRen ca]
    exact Iff.rfl
  constructor
  · intro j
    obtain ⟨p,t⟩ := cancel (rigidApp r _) (rigidApp r _) j
    exact ⟨g.mp (cancel r r p).2,t⟩
  · rintro ⟨k,t⟩
    exact ((Conv.refl _).app (g.mpr k)).app t

theorem hit (ca : Closed a) (cb : Closed b) (g : Guard d a) :
    Swaps a b constant (lam ident) := by
  rcases pin ca g with j|j
  · have f (t) : call a b constant (lam ident) t ≈β call d.x b constant (lam ident) t :=
      (((j.app (.refl _)).app (.refl _)).app (.refl _)).app (.refl _)
    exact (changeSides (f _) (f _)).mpr ((d.swap ..).mpr (.inr (.inl ⟨_,cb,.refl _⟩)))
  · exact j ..

theorem closedBits (d : Reader) (ca : Closed a) (cb : Closed b)
    (head : Rigid b → Rigid x) : Bit d a x b ↔ Bit d a x (eta b) := by
  by_cases e : ∃ t, b ≈β lam t
  · obtain ⟨t,g⟩ := e
    have j := g.trans ((etaLam t).symm.trans (etaCongr g.symm))
    have h (u) : body d a x b u ≈β body d a x (eta b) u :=
      (Conv.refl _).app (((((Conv.refl _).app j).app (.refl _)).app (.refl _)).app (.refl _))
    exact changeSides (h _) (h _)
  have r := head (fun _ j => e ⟨_,j⟩)
  rw [strip d ca r,strip d ca r]
  exact ⟨fun j => ⟨j.1,hit ca (show Closed (eta b) by
    simpa only [eta,Scope,wk,fixedRen cb] using
      (show Scope 1 b ∧ 0 < 1 from ⟨bigger cb 1,by decide⟩)) j.1⟩,
    fun j => ⟨j.1,hit ca cb j.1⟩⟩

theorem freeBits (d : Reader) (i : Nat) (r : Rigid b) :
    ¬ Bit d d.x b (v i) ∧ Bit d d.x b (eta (v i)) := by
  rw [strip d d.cx r,strip d d.cx r,d.swap,d.swap]
  refine ⟨?_,d.pass,.inl (etaLam _).symm⟩
  rintro ⟨_,e|⟨y,cy,j⟩|⟨_,h⟩⟩
  · exact rigidVar i _ e
  · exact Coupled.neverVar cy i j.symm
  · have z : constant ⬝ v i ⬝ ident ≈β ident :=
      full 2 ident (push ident (one (v i)))
    exact diffIL (z.symm.trans h)

def EncodedBit (d : Reader) (n c e s) :=
  Solves (normalized c (input d n e false)) (normalized c (input d n e true)) s

def OriginalBit (d : Reader) (n e) :=
  Solves (wrap (n+2) (input d n e false)) (wrap (n+2) (input d n e true)) d.x

theorem encodedSame (d : Reader) (hc : Markers (n+2) c) :
    ∀ s, Closed s → (EncodedBit d n c false s ↔ EncodedBit d n c true s) := by
  apply (Candidate.rows hc (valid ..) (valid ..) (valid ..) (valid ..)).mpr
  intro σ
  rw [subInput,subInput,subInput,subInput]
  exact closedBits d (σ.property (n+1) (by omega)) (σ.property n (by omega))
    (Universal.spineRigid (s:=σ.val))

theorem originalSplit (d : Reader) (n) :
    ¬ OriginalBit d n false ∧ OriginalBit d n true := by
  simp only [OriginalBit,Probe.originalRow,subInput,first d.cx,tail (show n < n+1 by omega)]
  apply freeBits
  apply Universal.spineRigid
  rw [tail (Nat.lt_succ_self _)]
  exact rigidVar _

theorem lose (d : Reader) (hc : Markers (n+2) c) : ¬ Point Closed (n+2) c d.x := by
  intro point
  exact (originalSplit d n).1 ((point _ _ _ _ (valid ..) (valid ..) (valid ..) (valid ..)
    (encodedSame d hc)).mpr (originalSplit d n).2)

/-- The construction and the loss of information, independently of
the separate proof of Simple. Every reader has the indicated equations. -/
theorem witness : ∃ d : Reader, Closed d.x ∧ ∀ m markers, Markers (m+2) markers →
    (∀ s, Closed s → (EncodedBit d m markers false s ↔ EncodedBit d m markers true s)) ∧
    (¬ OriginalBit d m false ∧ OriginalBit d m true) ∧ ¬ Point Closed (m+2) markers d.x := by
  obtain ⟨d⟩ := inhabitedReader
  exact ⟨d,d.cx,fun m _ h => ⟨encodedSame d h,originalSplit d m,lose d h⟩⟩

end FrontierResearch.SimpleGeneral
