import FrontierResearch.Simple81.Rigid

/-! C199. At the order-one witness a depth d has a visible prefix
of exactly max d 1 lambdas. At depths through two this is a bit. -/
namespace FrontierResearch.Simple81.Mask
open T Trace Rows Plotkin Hierarchy.Merge
local infixl:72 " ⬝ " => T.ap

def base := loop ⬝ (v 0 ⬝ loop)
def pivot := lam base
def field (d) := expand d pivot
def digit (d : Nat) := max d 1

theorem shut : Closed pivot := by simp [Closed,pivot,base,loop,delta]

theorem order : Candidate.Order 1 pivot := ⟨base,rigidApp rigidLoop _,.refl _⟩

theorem level (d) : Candidate.Order (digit d) (field d) := by
  cases d with
  | zero => exact order
  | succ d =>
    obtain ⟨p,c,a⟩ := Shift.wrapAt (rigidApp rigidLoop (v 0 ⬝ loop)) d
    rw [digit,show max (d+1) 1 = d+1 by omega,field,expand]
    refine ⟨p,c,Conv.abs ?_⟩
    rw [← a]
    exact expandCongr (openLambda _) _

theorem fieldIff (i j) : field i ≈β field j ↔ digit i = digit j := by
  constructor
  · intro e
    obtain ⟨_,a,b⟩ := level i
    obtain ⟨_,c,d⟩ := level j
    exact (Candidate.depth a c (b.symm.trans (e.trans d))).1
  · intro h
    unfold digit at h
    have g : i = j ∨ i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 := by omega
    rcases g with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .refl _
    · exact etaLam _
    · exact (etaLam _).symm

theorem exposed (i) : ∃ t, field i = lam t := by
  cases i <;> exact ⟨_,rfl⟩

theorem notRigid {t} (i) (h : Rigid t) : ¬field i ≈β t := by
  obtain ⟨_,e⟩ := exposed i
  rw [e]
  exact fun j => h _ j.symm

theorem loopApart (t) : ¬loop ≈β loop ⬝ t := by
  have same {n p} (j : Run n loop p) : p = loop := by
    induction n with
    | zero => cases j; rfl
    | succ n ih =>
      cases j with
      | step h g => rw [loopStill h] at g; exact ih g
  rintro ⟨_,_,_,a,b⟩
  obtain ⟨_,_,rfl,d,_⟩ := Rows.peel rigidLoop b
  have k := T.ap.inj (same a)
  exact rigidLoop _ (d.trans (by rw [k.1]; exact .refl _))

def view (x y z) := pair y (Orbit.two x z)
def lhs (i j) := view loop (field i) (loop ⬝ field j)
def rhs (k l) := view (field k) loop (loop ⬝ field l)

theorem sidesApart (i j k l) : ¬lhs i j ≈β rhs k l :=
  fun h => notRigid i rigidLoop (Orbit.pairInj h).1

theorem lhsIff (i j a b) :
    lhs i j ≈β lhs a b ↔ digit i = digit a ∧ digit j = digit b := by
  rw [← fieldIff,← fieldIff]
  constructor
  · intro h
    obtain ⟨k,r⟩ := Orbit.pairInj h
    rcases Orbit.twoCases r with ⟨_,e⟩|⟨e,_⟩
    · exact ⟨k,(cancel rigidLoop rigidLoop e).2⟩
    · exact (loopApart _ e.symm).elim
  · rintro ⟨k,r⟩
    exact pairCongr k (Orbit.twoCongr (.refl _) ((Conv.refl _).app r))

theorem rhsIff (i j a b) :
    rhs i j ≈β rhs a b ↔ digit i = digit a ∧ digit j = digit b := by
  rw [← fieldIff,← fieldIff]
  constructor
  · intro h
    rcases Orbit.twoCases (Orbit.pairInj h).2 with ⟨k,e⟩|⟨e,_⟩
    · exact ⟨k,(cancel rigidLoop rigidLoop e).2⟩
    · exact (notRigid _ (rigidApp rigidLoop _) e.symm).elim
  · rintro ⟨k,r⟩
    exact pairCongr (.refl _) (Orbit.twoCongr k ((Conv.refl _).app r))

def probe (a b c d : Nat) (x y z : T) := merge (lhs a b) (rhs c d) (view x y z)

theorem subProbe (a b c d σ x y z) :
    sub σ (probe a b c d x y z) = probe a b c d (sub σ x) (sub σ y) (sub σ z) := by
  simp only [probe,subMerge,lhs,rhs,view,subPair,Orbit.subTwo,sub,field,subExpand,fixed shut]
  rfl

theorem matchesIff (a b c d i j k l) :
    merge (lhs a b) (rhs c d) (lhs i j) ≈β merge (lhs a b) (rhs c d) (rhs k l) ↔
    (digit i = digit a ∧ digit j = digit b) ∧ (digit k = digit c ∧ digit l = digit d) := by
  rw [mergeIff,← lhsIff,← rhsIff]
  constructor
  · rintro (e|j|⟨e,_⟩)
    · exact (sidesApart _ _ _ _ e).elim
    · exact j
    · exact (sidesApart _ _ _ _ e).elim
  · exact fun j => .inr (.inl j)

end FrontierResearch.Simple81.Mask
