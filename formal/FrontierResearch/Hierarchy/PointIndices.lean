import FrontierResearch.Hierarchy.PointEquate
import FrontierResearch.Rows

/-! Two stars. Their centres communicate precisely when two leaves
carry the same index and β-convertible values. -/
namespace FrontierResearch.Hierarchy.Enumerable
open T Rows Realizers Enumerate
local infixl:72 " ⬝ " => T.ap

def other := lam ident
def label (n x) := tag 0 ⬝ n ⬝ x
def leaf (u i) := label (num i) (sample u i)

theorem different : ¬ ident ≈β other := by
  intro h
  cases uniqueNF (p:=ident) (q:=other) trivial trivial h

theorem hard (u i) : Rigid (leaf u i) := rigidApp (rigidApp (rigidApp rigidLoop _) _) _

theorem meet {u v i j} (e : leaf u i ≈β leaf v j) : i = j ∧ sample u i ≈β sample v j := by
  have r : Rigid (tag 0) := rigidApp rigidLoop _
  obtain ⟨a,b⟩ := cancel (rigidApp r _) (rigidApp r _) e
  exact ⟨numInj (uniqueNF (numNormal _) (numNormal _) (cancel r r a).2),b⟩

def pick (a b : T) (k : Nat) := if k = 0 then a else b

def Lists (l r u v : T) := ∀ j,
  sample l j ≈β pick ident other (diag j).2 ∧
  sample r j ≈β pick (leaf u (diag j).1) (leaf v (diag j).1) (diag j).2

def Left (u x) := x ≈β ident ∨ ∃ i, x ≈β leaf u i

variable {l r u v x y : T}

theorem leftConv (u) (e : x ≈β y) : Left u x ↔ Left u y := by
  have move {s t} (d : s ≈β t) : Left u t → Left u s := by
    rintro (k|⟨i,k⟩)
    · exact .inl (d.trans k)
    · exact .inr ⟨_,d.trans k⟩
  exact ⟨move e.symm,move e⟩

theorem outside (u) : ¬ Left u other := by
  rintro (e|⟨i,e⟩)
  · exact different e.symm
  · exact hard _ _ _ e.symm

theorem separate (disjoint : ¬ ∃ i, sample u i ≈β sample v i) (j) : ¬ Left u (leaf v j) := by
  rintro (e|⟨i,e⟩)
  · exact hard _ _ _ e
  · obtain ⟨rfl,p⟩ := meet e
    exact disjoint ⟨_,p.symm⟩

theorem invariant (s : Lists l r u v) (disjoint : ¬ ∃ i, sample u i ≈β sample v i)
    (h : Quotient.Linked (sample l) (sample r) x y) : Left u x ↔ Left u y := by
  induction h with
  | beta e => exact leftConv _ e
  | edge j =>
    rw [leftConv _ (s j).1,leftConv _ (s j).2]
    unfold pick
    split
    · exact iff_of_true (.inl (.refl _)) (.inr ⟨_,.refl _⟩)
    · exact iff_of_false (outside _) (separate disjoint _)
  | symm _ k => exact k.symm
  | trans _ _ k m => exact k.trans m

theorem meeting (s : Lists l r u v) :
    merge ⬝ l ⬝ r ⬝ ident ≈β merge ⬝ l ⬝ r ⬝ other ↔ ∃ i, sample u i ≈β sample v i := by
  rw [streamQuotient]
  constructor
  · intro e
    exact Classical.byContradiction fun bad => outside u ((invariant s bad e).mp (.inl (.refl _)))
  · rintro ⟨i,e⟩
    have atPair (k) : Quotient.Linked (sample l) (sample r) (pick ident other k)
        (pick (leaf u i) (leaf v i) k) := by
      have a := s (pairCode k i)
      rw [diag_pair] at a
      exact (Quotient.Linked.beta a.1.symm).trans ((Quotient.Linked.edge _).trans (.beta a.2))
    have eq : leaf u i ≈β leaf v i := (Conv.refl _).app e
    exact (atPair 0).trans ((Quotient.Linked.beta eq).trans (atPair 1).symm)

end FrontierResearch.Hierarchy.Enumerable
