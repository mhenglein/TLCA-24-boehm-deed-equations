import FrontierResearch.Existence.Matrix

/-! Finitely many equality comparisons cannot decide the existential bit.
The same two instances fool a whole finite adaptive decision tree. -/
namespace FrontierResearch.Existence
open T

/-- The query compares two independently assigned terms. This includes
the normalised deed question, even allowing open arguments. -/
def Bit (read : T → T → T) (p q s : T) := read s p ≈β read s q
def deedRead (c : Env) (s p : T) := ap (normalized c p) s

def Single (m : Nat) (p q : T) :=
  ∃ y, Closed y ∧ ∀ x, Closed x → (Original m p q x ↔ x ≈β y)

theorem Single.existsSolution {m p q} (h : Single m p q) : HasSolution m p q := by
  obtain ⟨y,hy,l⟩ := h
  exact ⟨y,hy,(l y hy).mpr (.refl _)⟩

theorem collision (n : Nat) (read : T → T → T) (ss : List T) :
    ∃ p q r, Domain (n+2) p ∧ Domain (n+2) q ∧ Domain (n+2) r ∧
      Single (n+2) p q ∧ ¬ HasSolution (n+2) p r ∧
      ∀ s ∈ ss, Bit read p q s ↔ Bit read p r s := by
  obtain ⟨N,bad⟩ := large ss.length
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt bad
  apply capacity N ss (fun s i => read s (lhs n N i)) (fun s a => read s (rhs n N a))
  intro a b i hi same
  have reject (u w : Nat) (yes : u.testBit i = true) (neg : w.testBit i = false)
      (h : ∀ s ∈ ss, Bit read (lhs n N i) (rhs n N u) s ↔
          Bit read (lhs n N i) (rhs n N w) s) : False := by
    refine no ⟨_,_,_,lhsInput n hi,rhsInput n N u,rhsInput n N w,
      ⟨vector N u,(vectorSafe N u).1,?_⟩,?_,h⟩
    · intro x hx
      simp only [lookup n hi u hx,yes,eq_self,and_true]
    · rintro ⟨x,hx,e⟩
      exact Bool.false_ne_true (neg.symm.trans ((lookup n hi w hx).mp e).2)
  cases ea : a.testBit i <;> cases eb : b.testBit i
  · rfl
  · exact (reject b a eb ea fun s hs => (same s hs).symm).elim
  · exact (reject a b ea eb same).elim
  · rfl

theorem finite (n : Nat) (c : Env) (ss : List T) :
    ∃ p q r, Domain (n+2) p ∧ Domain (n+2) q ∧ Domain (n+2) r ∧
      Single (n+2) p q ∧ ¬ HasSolution (n+2) p r ∧
      ∀ s ∈ ss, Solves (normalized c p) (normalized c q) s ↔
        Solves (normalized c p) (normalized c r) s :=
  collision n (deedRead c) ss

inductive Tree where
  | done (answer : Bool)
  | ask (probe : T) (yes no : Tree)

def Tree.queries : Tree → List T
  | .done _ => []
  | .ask s y n => s :: (y.queries ++ n.queries)

noncomputable def Tree.run (reply : T → Prop) : Tree → Bool := by
  classical
  exact fun t => Tree.rec (fun b => b) (fun s _ _ l r => if reply s then l else r) t

theorem Tree.agree (t : Tree) {l r : T → Prop}
    (same : ∀ s ∈ t.queries, l s ↔ r s) : t.run l = t.run r := by
  induction t with
  | done b => rfl
  | ask s y n yl nl =>
    simp only [queries,List.mem_cons,List.mem_append] at same
    have a := yl (fun u h => same u (.inr (.inl h)))
    have b := nl (fun u h => same u (.inr (.inr h)))
    classical
    change (if l s then y.run l else n.run l) = (if r s then y.run r else n.run r)
    simp only [a,b,propext (same s (.inl rfl))]

def Promise (m : Nat) (p q : T) :=
  Domain m p ∧ Domain m q ∧ (Single m p q ∨ ¬ HasSolution m p q)

/-- No bounded adaptive classifier, even with the empty-or-single-class promise. -/
theorem adaptive (n : Nat) (c : Env) (t : Tree) :
    ¬ ∀ p q, Promise (n+2) p q →
      (t.run (Solves (normalized c p) (normalized c q)) = true ↔ HasSolution (n+2) p q) := by
  intro ok
  obtain ⟨p,q,r,hp,hq,hr,one,none,h⟩ := finite n c t.queries
  have a := (ok p q ⟨hp,hq,.inl one⟩).mpr one.existsSolution
  exact none ((ok p r ⟨hp,hr,.inr none⟩).mp ((t.agree h).symm.trans a))

end FrontierResearch.Existence
