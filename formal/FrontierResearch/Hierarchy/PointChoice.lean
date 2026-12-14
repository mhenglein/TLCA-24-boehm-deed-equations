import FrontierResearch.Hierarchy.PointIndices

/-! Compile both projections of the diagonal enumeration, then
generate the endpoints and indexed labels from open programs. -/
namespace FrontierResearch.Hierarchy.Enumerable
open T Realizers Trace Enumerate
local infixl:72 " ⬝ " => T.ap

def choose (k a b : T) := k ⬝ a ⬝ lam (lam (wk (wk b))) ⬝ ident

theorem subChoose (σ k a b) : sub σ (choose k a b) =
    choose (sub σ k) (sub σ a) (sub σ b) := by
  simp only [choose,sub,throughWk]
  rfl

theorem chooseEq {k i} (e : k ≈β num i) (a b) :
    choose k a b ≈β pick a b i := by
  apply Conv.trans (((e.app (.refl a)).app (.refl _)).app (.refl _))
  cases i with
  | zero => exact (zeroCase ..).conv
  | succ n =>
    apply Conv.trans (succCase ..).conv
    apply Conv.trans ((Par.beta (idle _) (idle _)).conv.app (.refl _))
    rw [sub,throughWk,dropWk]
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [dropWk]
    exact .refl _

structure Decoder where
  fst : T
  snd : T
  fstClosed : Closed fst
  sndClosed : Closed snd
  first : ∀ j, Program.invoke fst (num j) ≈β num (diag j).1
  second : ∀ j, Program.invoke snd (num j) ≈β num (diag j).2

theorem implemented : Nonempty Decoder := by
  obtain ⟨p,a,h⟩ := Program.diagMaps.left.given
  obtain ⟨q,b,g⟩ := Program.diagMaps.right.given
  have l (j) : Budget.Path 0 (Program.invoke p (num j)) (num (diag j).1) :=
    h j _ Budget.Path.nil
  have r (j) : Budget.Path 0 (Program.invoke q (num j)) (num (diag j).2) :=
    g j _ Budget.Path.nil
  exact ⟨p,q,a,b,fun j => (l j).conv,fun j => (r j).conv⟩

variable (d : Decoder)

def entry (n u : T) := label n (u ⬝ n)
def center (j : T) := choose (Program.invoke d.snd j) ident other
def mark (u v j : T) := choose (Program.invoke d.snd j)
  (entry (Program.invoke d.fst j) u) (entry (Program.invoke d.fst j) v)
def centers := lam (center d (v 0))
def marks (u v) := lam (mark d (wk u) (wk v) (T.v 0))

theorem subCenter (σ j) : sub σ (center d j) = center d (sub σ j) := by
  rw [center,subChoose,Program.subInvoke,fixed d.sndClosed]
  rfl

theorem subMark (σ u v j) : sub σ (mark d u v j) =
    mark d (sub σ u) (sub σ v) (sub σ j) := by
  simp only [mark,subChoose,entry,label,Program.subInvoke,sub,fixed d.fstClosed,
    fixed d.sndClosed,fixed (tagClosed _)]

theorem subMarks (σ u v) : sub σ (marks d u v) = marks d (sub σ u) (sub σ v) := by
  rw [marks,sub,subMark,throughWk,throughWk]
  rfl

theorem centersClosed : Closed (centers d) := by
  have c := Commands.substituted (n:=0) (σ:=fun _ => ident)
    (by intro i; exact Nat.zero_lt_succ _) (centers d)
  rw [centers,sub,subCenter] at c
  exact c

theorem lists (u v) : Lists (centers d) (marks d u v) u v := by
  intro j
  constructor
  · apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [subCenter]
    exact chooseEq (d.second j) _ _
  · apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [subMark,dropWk,dropWk]
    have e (t) : entry (Program.invoke d.fst (num j)) t ≈β leaf t (diag j).1 :=
      ((Conv.refl _).app (d.first j)).app ((Conv.refl _).app (d.first j))
    apply Conv.trans (chooseEq (d.second j) _ _)
    unfold pick
    split <;> exact e _

end FrontierResearch.Hierarchy.Enumerable
