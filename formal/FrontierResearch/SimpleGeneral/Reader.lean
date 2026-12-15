import FrontierResearch.Hierarchy.PointDisplay
import FrontierResearch.Hierarchy.PointCriterion

/-! The reader of C204. The second operator checks where the data
argument can be used. Its two sample tags are private to this test. -/
namespace FrontierResearch.SimpleGeneral
open T Trace Rows Plotkin Hierarchy
local infixl:72 " ⬝ " => T.ap

open Merge
open Hierarchy.Quotient (rigidTag)
open Commands (Alphabet H subH)

def payload (h d : T) := d ⬝ h ⬝ d ⬝ h
def pack (h d : T) := pair d (payload h d)
def target (a : T) := pair ident a
def testBody (h v : T) :=
  tag 1 ⬝ merge (pack h (tag 2)) (pack h (tag 3)) v
def tester (h) := lam (testBody (wk h) (v 0))
def Checks (h k) := k ⬝ tester h ⬝ tag 2 ≈β k ⬝ tester h ⬝ tag 3
def Ground (q) := ∃ y, Closed y ∧ q ≈β y
def Allows (h q k p) :=
  q ≈β eta q ∨ Ground q ∨ Checks h k ∧ k ⬝ q ⬝ ident ≈β p

def call (a q k p t : T) := a ⬝ q ⬝ k ⬝ p ⬝ t
def Swaps (a q k p : T) := call a q k p ident ≈β call a q k p (lam ident)

theorem subPack (σ h d) : sub σ (pack h d) = pack (sub σ h) (sub σ d) := by
  simp only [pack,subPair,payload,sub]

theorem subTestBody (σ h t) :
    sub σ (testBody h t) = testBody (sub σ h) (sub σ t) := by
  simp only [testBody,sub,subMerge,subPack,fixed (tagClosed _)]

theorem subTester (σ h) : sub σ (tester h) = tester (sub σ h) := by
  simp only [tester,sub,subTestBody,throughWk]
  rfl

theorem beta (t a) : lam t ⬝ a ≈β sub (one a) t :=
  (Par.beta (idle _) (idle _)).conv

theorem testAt (h u) : tester h ⬝ u ≈β testBody h u := by
  refine (beta ..).trans ?_
  rw [subTestBody,dropWk]
  exact .refl _

theorem testIff (h u w) : tester h ⬝ u ≈β tester h ⬝ w ↔
    u ≈β w ∨ Across (pack h (tag 2)) (pack h (tag 3)) u w := by
  rw [changeSides (testAt ..) (testAt ..),testBody,testBody,label,mergeIff]

theorem packsAgree (h) :
    tester h ⬝ pack h (tag 2) ≈β tester h ⬝ pack h (tag 3) :=
  (testIff ..).mpr (.inr (.inl ⟨.refl _,.refl _⟩))

/-- Behavioural interface used in the rest of the proof. -/
structure Reader where
  x : T
  h : T
  cx : Closed x
  ch : Closed h
  nh : Normal h
  force : payload h ident ≈β x
  order : ∃ b, x = wrap 4 b
  tagAt : ∀ q k p t, ∃ z, call x q k p t ≈β tag 0 ⬝ z
  params : ∀ {q k p t f a b u}, call x q k p t ≈β call x f a b u →
    q ≈β f ∧ k ≈β a ∧ p ≈β b
  last : ∀ q k p t u, call x q k p t ≈β call x q k p u ↔
    t ≈β u ∨ Allows h q k p ∧ Across ident (lam ident) t u

theorem diffIL : ¬ ident ≈β lam ident := by
  intro e
  have t := uniqueNF (p:=ident) (q:=lam ident) trivial trivial e
  contradiction

theorem Reader.swap (d : Reader) (q k p) :
    Swaps d.x q k p ↔ Allows d.h q k p := by
  rw [Swaps,d.last]
  exact ⟨fun e => (e.resolve_left diffIL).1,
    fun e => .inr ⟨e,.inl ⟨.refl _,.refl _⟩⟩⟩

theorem Reader.rigid (d : Reader) (q k p t) : Rigid (call d.x q k p t) := by
  obtain ⟨z,e⟩ := d.tagAt q k p t
  exact fun _ g => rigidApp (rigidTag 0) _ _ (e.symm.trans g)

end FrontierResearch.SimpleGeneral
