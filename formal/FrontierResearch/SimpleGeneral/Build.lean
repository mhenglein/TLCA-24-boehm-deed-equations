import FrontierResearch.SimpleGeneral.Reader

/-! Construct the closed reader, including the delay which occurs
as data in its own test. No enumeration of open λ-terms is required. -/
namespace FrontierResearch.SimpleGeneral
open T Trace Rows Plotkin Hierarchy
local infixl:72 " ⬝ " => T.ap

open Merge
open Commands (Alphabet H subH)
open Hierarchy.Quotient (Exact All fullReader memberClosed hasClosed)
open Diagonal (fields components)
open OpenLaw (pairEq pairCongr wkCongr)

namespace Build

def both (h k q : T) := pair (k ⬝ tester h ⬝ tag 2) (k ⬝ q ⬝ ident)
def goal (h k p : T) := pair (k ⬝ tester h ⬝ tag 3) p

/-- Equality of the results on u,v implements the disjunction. -/
def either (x y u v t : T) := whenEqual x y u v t

theorem eitherIff (x y u v : T) :
    either x y u v u ≈β either x y u v v ↔ u ≈β v ∨ x ≈β y := by
  rw [either,either,condition]
  exact ⟨Or.imp_right And.left,
    Or.imp_right (fun h => ⟨h,.inl ⟨.refl _,.refl _⟩⟩)⟩

def gate₁ (s : Alphabet) (h q k p t) :=
  either (both h k q) (goal h k p) (H s 0 q) (H s 0 ident) t

def gate₂ (s : Alphabet) (h q k p t) :=
  either (gate₁ s h q k p (H s 0 q)) (gate₁ s h q k p (H s 0 ident)) q (eta q) t

def test (s : Alphabet) (h q k p t) :=
  whenEqual (gate₂ s h q k p q) (gate₂ s h q k p (eta q)) ident (lam ident) t

def out (s : Alphabet) (h q k p t) :=
  tag 0 ⬝ fields q k p (test s h q k p t)

def program (s : Alphabet) := wrap 5 (out s (v 4) (v 3) (v 2) (v 1) (v 0))
def value (s : Alphabet) (h) := wrap 4 (out s h (v 3) (v 2) (v 1) (v 0))

theorem groundIff {s} (exactly : Exact All s) (q) :
    H s 0 q ≈β H s 0 ident ↔ Ground q := by
  rw [exactly]
  constructor
  · rintro (a|⟨a,_⟩)
    · exact ⟨_,DeedProbe.safeI.1,a⟩
    · exact hasClosed a
  · rintro ⟨y,c,e⟩
    exact .inr ⟨⟨y,trivial,by rw [Program.run,fixed c]; exact e⟩,
      memberClosed _ DeedProbe.safeI.1⟩

theorem implements {s} (exactly : Exact All s) (h q k p t u) :
    test s h q k p t ≈β test s h q k p u ↔
      t ≈β u ∨ Allows h q k p ∧ Across ident (lam ident) t u := by
  have z : both h k q ≈β goal h k p ↔ Checks h k ∧ k ⬝ q ⬝ ident ≈β p :=
    ⟨fun e => pairEq e, fun ⟨a,b⟩ => pairCongr a b⟩
  simp only [test,condition,gate₂,eitherIff,gate₁,z,groundIff exactly,Allows]

theorem subOut (σ s h q k p t) :
    sub σ (out s h q k p t) =
      out s (sub σ h) (sub σ q) (sub σ k) (sub σ p) (sub σ t) := by
  simp only [out,fields,sub,throughWk,test,gate₂,gate₁,either,both,goal,subWhenEqual,
    subTester,subPair,subH,subEta,fixed (tagClosed _)]
  rfl

theorem programClosed (s) : Closed (program s) := by
  have g := Commands.substituted (n:=5) (σ:=fun i => if i < 5 then v i else ident)
    (by intro i; split; exact ‹_›; exact bigger DeedProbe.safeI.1 _)
    (out s (v 4) (v 3) (v 2) (v 1) (v 0))
  rw [subOut] at g
  exact g

theorem applyProgram (s) {h} (ch : Closed h) :
    program s ⬝ h ≈β value s h := by
  refine (beta ..).trans ?_
  simp only [value,wrap,sub,subOut,ext,one,fixedRen ch]
  exact .refl _

theorem valueClosed (s) {h} (ch : Closed h) : Closed (value s h) := by
  have g := Commands.substituted (n:=4) (σ:=fun i => if i < 4 then v i else ident)
    (by intro i; split; exact ‹_›; exact bigger DeedProbe.safeI.1 _)
    (out s h (v 3) (v 2) (v 1) (v 0))
  rw [subOut,fixed ch] at g
  exact g

theorem compute (s) {h} (ch : Closed h) (q k p t) :
    call (value s h) q k p t ≈β out s h q k p t := by
  have e := full 4 (out s h (v 3) (v 2) (v 1) (v 0)) (push t (push p (push k (one q))))
  rw [subOut,fixed ch] at e
  exact e
end Build

open Build

/-- The program accepts h as its first argument. Hence the normal
delay of the whole program supplies the needed recursive argument. -/
theorem cleanDelay : ∃ d : Reader, EtaFree d.h := by
  obtain ⟨s,exactly⟩ := fullReader
  let h := DeedProbe.delay (program s)
  have c := programClosed s
  have ch : Closed h := (DeedProbe.delaySafe c).1
  have f : payload h ident ≈β value s h :=
    ((((Budget.identity h).conv.app (.refl _)).trans (DeedProbe.force c)).app
      (.refl _)).trans (applyProgram s ch)
  refine ⟨⟨value s h,h,valueClosed s ch,ch,(DeedProbe.delaySafe c).2.1,f,
    ⟨_,rfl⟩,fun q k p t => ⟨_,compute s ch q k p t⟩,?_,?_⟩,(DeedProbe.delaySafe c).2.2⟩
  · intro q k p t a b u w j
    have e := (changeSides (compute s ch q k p t) (compute s ch a b u w)).mp j
    obtain ⟨f,g,l,_⟩ := components ((label 0 _ _).mp e)
    exact ⟨f,g,l⟩
  · intro q k p t u
    rw [changeSides (compute s ch ..) (compute s ch ..), ← implements exactly]
    constructor
    · intro a
      exact (components ((label 0 _ _).mp a)).2.2.2
    · intro a
      exact (Conv.refl _).app (((Conv.refl _).app (wkCongr a)).abs)

theorem inhabitedReader : Nonempty Reader := by
  obtain ⟨d,_⟩ := cleanDelay
  exact ⟨d⟩

end FrontierResearch.SimpleGeneral
