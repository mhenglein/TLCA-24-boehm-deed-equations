import FrontierResearch.Hierarchy.PointChoice

/-! Existential quantification over numerals, expressed by one equation
with two arbitrary program arguments. The template version quantifies
over a represented family of open equations in one common parameter. -/
namespace FrontierResearch.Hierarchy.Enumerable
open T Realizers Trace
local infixl:72 " ⬝ " => T.ap

def side (d : Decoder) (a u v : T) := merge ⬝ centers d ⬝ marks d u v ⬝ a
def test (d a) := wrap 2 (side d a (v 1) (v 0))

theorem subSide (d σ a u v) :
    sub σ (side d a u v) = side d (sub σ a) (sub σ u) (sub σ v) := by
  simp only [side,sub,fixed mergeClosed,fixed (centersClosed _),subMarks]

theorem testClosed (d) {a} (c : Closed a) : Closed (test d a) := by
  have t := Commands.substituted (n:=0) (σ:=fun _ => ident)
    (by intro i; exact Nat.zero_lt_succ _) (test d a)
  rw [test,subWrap,subSide,fixed c] at t
  exact t

theorem compute (d) {a} (c : Closed a) (u v) : test d a ⬝ u ⬝ v ≈β side d a u v := by
  have e := full 2 (side d a (T.v 1) (T.v 0)) (push v (one u))
  rw [subSide,fixed c] at e
  exact e

theorem disjunction :
    ∃ m n, Closed m ∧ Closed n ∧ ∀ u v,
      (m ⬝ u ⬝ v ≈β n ⬝ u ⬝ v ↔ ∃ i, u ⬝ num i ≈β v ⬝ num i) := by
  obtain ⟨d⟩ := implemented
  have a : Closed ident := Nat.zero_lt_succ _
  have b : Closed other := Nat.zero_lt_succ _
  refine ⟨_,_,testClosed d a,testClosed d b,fun u v => ?_⟩
  rw [changeSides (compute _ a ..) (compute _ b ..)]
  exact meeting (lists d u v)

def compile (p x : T) := lam (Program.realize (Program.invoke p (v 0)) (wk x))

theorem compileSub {p} (c : Closed p) (σ x) :
    sub σ (compile p x) = compile p (sub σ x) := by
  rw [compile,sub,Program.realizeSub,Program.subInvoke,fixed c,throughWk]
  rfl

theorem implement {a : Env} (h : Program.Maps a) :
    ∃ p, Closed p ∧ ∀ x i, compile p x ⬝ num i ≈β Program.run (a i) x := by
  obtain ⟨p,c,e⟩ := h.given
  refine ⟨p,c,fun x i => ?_⟩
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [Program.realizeSub,Program.subInvoke,fixed c,dropWk]
  exact (Program.materialize (p:=a i) (e i _ Budget.Path.nil) x).conv

def instanceTest (m p q x) := m ⬝ compile p x ⬝ compile q x
def operator (m p q) := lam (instanceTest m p q (v 0))

theorem subInstance {m p q} (c : Closed m) (a : Closed p) (b : Closed q) (σ x) :
    sub σ (instanceTest m p q x) = instanceTest m p q (sub σ x) := by
  simp only [instanceTest,sub,fixed c,compileSub a,compileSub b]

theorem opClosed {m p q} (c : Closed m) (a : Closed p) (b : Closed q) :
    Closed (operator m p q) := by
  have t := Commands.substituted (n:=0) (σ:=fun _ => ident)
    (by intro i; exact Nat.zero_lt_succ _) (operator m p q)
  rw [operator,sub,subInstance c a b] at t
  exact t

theorem applyOp {m p q} (c : Closed m) (a : Closed p) (b : Closed q) (x) :
    operator m p q ⬝ x ≈β instanceTest m p q x := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subInstance c a b]
  exact .refl _

theorem templates {a b : Env} (ha : Program.Maps a) (hb : Program.Maps b) :
    ∃ s t, Closed s ∧ Closed t ∧ ∀ x,
      (s ⬝ x ≈β t ⬝ x ↔ ∃ i, Program.run (a i) x ≈β Program.run (b i) x) := by
  obtain ⟨p,c,f⟩ := implement ha
  obtain ⟨q,d,g⟩ := implement hb
  obtain ⟨m,n,u,v,h⟩ := disjunction
  refine ⟨_,_,opClosed u c d,opClosed v c d,fun x => ?_⟩
  rw [changeSides (applyOp u c d _) (applyOp v c d _),instanceTest,instanceTest,h]
  exact exists_congr fun i => changeSides (f x i) (g x i)

end FrontierResearch.Hierarchy.Enumerable
