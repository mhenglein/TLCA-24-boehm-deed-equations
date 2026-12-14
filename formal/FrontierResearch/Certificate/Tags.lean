import FrontierResearch.Certificate.Returns
import FrontierResearch.ProbeLimits

/-! Two tags check arithmetic and the entire proposed solution.
The second component of the proposed pair uses N s (N I x).
It avoids an eta redex while N I x = x still forces the right copy. -/
namespace FrontierResearch.Period
open T Trace Plotkin Rows Church
local infixl:72 " ⬝ " => T.ap

def numberPart (a) := a ⬝ second
def wheel (u : T) :=
  lam (lam (v 0 ⬝ (v 0 ⬝ (wk (wk u) ⬝ v 0 ⬝ (v 1 ⬝ v 1 ⬝ v 0)))))
def copy (u : T) :=
  lam (lam (wk (wk u) ⬝ v 1 ⬝ (wk (wk u) ⬝ ident ⬝ v 0)))
def recordOf (u : T) := pair (wheel u) (copy u)
def source (a : T) :=
  let u := wk (wk (numberPart a))
  lam (lam (triple (wk (wk a)) (u ⬝ v 1 ⬝ (v 1 ⬝ v 0)) (u ⬝ ident ⬝ v 0)))
def target (a : T) :=
  let u := numberPart a
  lam (lam (triple (wk (wk (recordOf u))) (v 1 ⬝ (wk (wk u) ⬝ v 1 ⬝ v 0)) (v 0)))

theorem subRecord (s u) : sub s (recordOf u) = recordOf (sub s u) := by
  simp only [recordOf,subPair,wheel,copy,sub,throughWk]
  rfl

theorem subSource (s a) : sub s (source a) = source (sub s a) := by
  simp only [source,sub,subTriple,throughWk,numberPart,fixedJ]
  rfl

theorem subTarget (s a) : sub s (target a) = target (sub s a) := by
  simp only [target,sub,subTriple,throughWk,subRecord,numberPart,fixedJ]
  rfl

theorem shutPart {x} (h : Closed x) : Closed (numberPart x) :=
  ⟨h,by simp [second]⟩

theorem shutRecord {u} (h : Closed u) : Closed (recordOf u) := by
  have a := bigger h 2
  apply Observe.pairScope
  · simp only [wheel,wk,fixedRen h]
    simp [a]
  · simp only [copy,wk,fixedRen h]
    simp [a,ident]

theorem shutSource {x} (h : Closed x) : Closed (source x) := by
  simp only [source,triple,wk,fixedRen h,fixedRen (shutPart h),ren,Closed,Scope]
  have a := bigger h 3
  have b := bigger (shutPart h) 3
  simp [a,b,ident,up]

theorem liftConv {a b} (h : a ≈β b) : wk a ≈β wk b :=
  h.map wk fun e => e.rename _

theorem pairCongr {a b c d} (h : a ≈β b) (j : c ≈β d) :
    pair a c ≈β pair b d :=
  (((Conv.refl _).app (liftConv h)).app (liftConv j)).abs

theorem tripleEq {a b c u w z} :
    triple a b c ≈β triple u w z ↔ a ≈β u ∧ b ≈β w ∧ c ≈β z := by
  constructor
  · intro h
    have get {i} (hi : i < 3) :=
      (ports a b c hi).symm.trans ((h.app (.refl _)).trans (ports u w z hi))
    exact ⟨get (i:=2) (by decide),get (i:=1) (by decide),get (i:=0) (by decide)⟩
  · rintro ⟨i,j,k⟩
    exact ((((Conv.refl _).app (liftConv i)).app (liftConv j)).app (liftConv k)).abs

def Commutes (u : T) :=
  u ⬝ v 1 ⬝ (v 1 ⬝ v 0) ≈β v 1 ⬝ (u ⬝ v 1 ⬝ v 0)
def AtId (u : T) := u ⬝ ident ⬝ v 0 ≈β v 0

theorem tags {x} (h : Closed x) :
    source x ≈β target x ↔
      x ≈β recordOf (numberPart x) ∧ Commutes (numberPart x) ∧ AtId (numberPart x) := by
  have c := shutPart h
  simp only [source,target,wk,fixedRen h,fixedRen c,fixedRen (shutRecord c)]
  exact (wrap_iff 2 _ _).trans tripleEq

end FrontierResearch.Period
