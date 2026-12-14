import FrontierResearch.Hierarchy.PointReturn

/-! The recurrent test detects failure to generate any chosen
closed literal, even a term with redexes of its own. -/
namespace FrontierResearch.Hierarchy.Permanent
open T Rows Interpolate DeedProbe
local infixl:72 " ⬝ " => T.ap

variable {i n : Nat} {p q t r : T}

theorem cycleBad (t) : ¬ Normal (cycle t) := fun h => h.2.1.1 _ rfl

theorem cycleClosed (c : Closed t) : Closed (cycle t) :=
  ⟨⟨genClosed c,genClosed c⟩,safeI.1⟩

theorem cycleRigid (c : Closed t) : Rigid (cycle t) := by
  rintro u ⟨_,_,_,a,b⟩
  obtain ⟨_,f⟩ := returns c a
  obtain ⟨_,h,_⟩ := peelLam (b.cat f)
  contradiction

theorem cycleMin (c : Closed t) (a : Run i (cycle t) q) (b : Has q (cycle t)) :
    cycle t = q := by
  have bad : ¬ Normal q := by
    intro j
    obtain ⟨_,h⟩ := returns c a
    exact cycleBad t (by
      have m : ∀ {k r}, Run k q r → r = q := by
        intro k r l
        induction k generalizing r with
        | zero => cases l; rfl
        | succ _ ih =>
          cases l with
          | step g f => rw [still j g] at f; exact ih f
      rw [m h]
      exact j)
  cases b with
  | here => rfl
  | right e => exact (bad (e.normal trivial)).elim
  | left e =>
    cases e with
    | here => exact (cycleRigid c _ (a.conv.trans (openGen c).conv)).elim
    | left e | right e => exact (bad (e.normal (genNormal c))).elim

theorem recurrent (c : Closed t) : Recurrent (cycle t) := by
  refine ⟨cycleClosed c,cycleRigid c,returns c,cycleMin c,?_,?_⟩
  · intro e
    cases e with
    | right g => exact frozenLoop.abnormal (g.normal trivial)
    | left g =>
      cases g with
      | left g | right g => exact frozenLoop.abnormal (g.normal (genNormal c))
  · intro e
    cases e with
    | left g | right g => exact cycleBad t (g.normal (by simp [delta,Head]))

theorem Has.replace (h : Has t p) (j : Run i t q) :
    ∃ r, Run i p r ∧ Has q r := by
  induction h with
  | here => exact ⟨_,j,.here⟩
  | @left _ a _ ih =>
    obtain ⟨_,f,g⟩ := ih
    exact ⟨_,f.map (· ⬝ a) (fun b => .app b (idle _)),.left g⟩
  | @right a _ _ ih =>
    obtain ⟨_,f,g⟩ := ih
    exact ⟨_,f.map (a ⬝ ·) (fun b => .app (idle _) b),.right g⟩
  | under _ ih =>
    obtain ⟨_,f,g⟩ := ih
    exact ⟨_,f.map lam Par.abs,.under g⟩

theorem Absent.blocks (h : Absent t p) (c : Closed t) : Absent (cycle t) p := by
  intro i r j g
  obtain ⟨_,f,b⟩ := g.replace (output c)
  have field : Has t (state t t) := .left (.left (.right .here))
  exact h (j.cat f) (field.trans b)

theorem Omits.blocks (h : Omits t p) (c : Closed t) : Omits (cycle t) p := by
  obtain ⟨_,_,j,a⟩ := h
  exact ⟨_,_,j,a.blocks c⟩

theorem Omits.move (h : Omits t p) (e : p ≈β q) : Omits t q := by
  obtain ⟨_,_,j,k⟩ := h
  obtain ⟨_,_,_,a,b⟩ := e
  obtain ⟨_,g,l⟩ := grid a j
  exact ⟨_,_,b.cat g,k.later l⟩

theorem lone (c : Recurrent t) (l : Omits t p) (r : Omits t q)
    (h : Agrees n p q t) : p ≈β q := by
  obtain ⟨_,_,a,b⟩ := l
  obtain ⟨_,_,j,k⟩ := r
  exact a.conv.trans ((sameAtReturn (n:=n) c b k
    ((a.conv.inst _).symm.trans (h.trans (j.conv.inst _)))).trans j.conv.symm)

theorem generators (d : ¬ p ≈β q) (a : Agrees n p q loop)
    (h : ∀ t, Closed t → Agrees n p q (cycle t)) : Repeated p ∧ Repeated q := by
  constructor
  · intro _ _ r t c g
    exact d (withLoop (recurrent c) ⟨_,_,r,g.blocks c⟩ a (h _ c))
  · intro _ _ r t c g
    exact d (withLoop (recurrent c) ⟨_,_,r,g.blocks c⟩ (Conv.symm a)
      (Conv.symm (h _ c))).symm

end FrontierResearch.Hierarchy.Permanent
