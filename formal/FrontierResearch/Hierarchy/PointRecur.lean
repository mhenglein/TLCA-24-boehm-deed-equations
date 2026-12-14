import FrontierResearch.Hierarchy.PointTwins

/-! A recurrent marker can move between readings of a join.
Restore it to its starting expression at an overlap. -/
namespace FrontierResearch.Hierarchy.Permanent
open T Rows Trace Interpolate
local infixl:72 " ⬝ " => T.ap

def Absent (t p : T) := ∀ {i q}, Run i p q → ¬ Has t q
def Omits (t p : T) := ∃ i q, Run i p q ∧ Absent t q
def UniversalGenerator (p : T) := ∀ t, Closed t → ¬ Absent t p
def Repeated (p : T) := ∀ {i q}, Run i p q → UniversalGenerator q

structure Recurrent (t : T) : Prop where
  closed : Closed t
  rigid : Rigid t
  back : ∀ {i q}, Run i t q → ∃ j, Run j q t
  minimal : ∀ {i q}, Run i t q → Has q t → t = q
  noLoop : ¬ Has loop t
  away : ¬ Has t loop

variable {n i : Nat} {p q r t u : T}

theorem Absent.later (a : Absent t p) (h : Run i p q) : Absent t q :=
  fun e => a (h.cat e)

theorem Absent.left (a : Absent t (p ⬝ q)) : Absent t p :=
  fun e g => a (e.map (· ⬝ q) (fun j => .app j (idle _))) (.left g)

theorem Absent.right (a : Absent t (p ⬝ q)) : Absent t q :=
  fun e g => a (e.map (p ⬝ ·) (fun j => .app (idle _) j)) (.right g)

theorem Absent.under (a : Absent t (lam p)) : Absent t p :=
  fun e g => a (e.map lam Par.abs) (.under g)

theorem Stamp.present (a : Stamp t true n p q) :
    p = q ∨ ∃ i u, Run i t u ∧ Has u q := by
  induction a with
  | name => exact .inl rfl
  | fill e => exact .inr ⟨_,_,e,.here⟩
  | abs _ ih =>
    rcases ih with e | ⟨_,_,g,h⟩
    · exact .inl (congrArg lam e)
    · exact .inr ⟨_,_,g,.under h⟩
  | app _ _ l r =>
    rcases l with e | ⟨_,_,g,h⟩
    · rcases r with j | ⟨_,_,g,h⟩
      · exact .inl (by rw [e,j])
      · exact .inr ⟨_,_,g,.right h⟩
    · exact .inr ⟨_,_,g,.left h⟩

theorem Stamp.start (a : Stamp t true n p t) (c : Recurrent t) :
    p = v n ∨ p = t := by
  cases a with
  | name => exact .inr rfl
  | fill => exact .inl rfl
  | abs g =>
    rcases g.present with j | ⟨_,_,h,k⟩
    · rw [j]; exact .inr rfl
    · have b := c.minimal h (.under k)
      have m := k.height
      rw [← b,ht] at m
      omega
  | app l r =>
    rcases l.present with j | ⟨_,_,h,k⟩
    · rcases r.present with d | ⟨_,_,h,k⟩
      · rw [j,d]; exact .inr rfl
      · have b := c.minimal h (.right k)
        have m := k.height
        rw [← b,ht] at m
        omega
    · have b := c.minimal h (.left k)
      have m := k.height
      rw [← b,ht] at m
      omega

theorem Stamp.mark (a : Stamp t true n p q) (c : Recurrent t)
    (h : Run i t q) (g : Absent t p) : p ≈β v n := by
  obtain ⟨_,e⟩ := c.back h
  obtain ⟨_,j,k⟩ := a.run c.closed c.rigid e
  rcases k.start c with rfl | rfl
  · exact j.conv
  · exact (g j .here).elim

theorem Stamp.compare (a : Stamp t true n p r) (b : Stamp t true n q r)
    (c : Recurrent t) (l : Absent t p) (d : Absent t q) : p ≈β q := by
  induction a generalizing q with
  | name h' =>
    cases b with
    | name => exact .refl _
    | fill h => exact ((Stamp.name h').mark c h l)
  | fill h => exact (b.mark c h d).symm
  | @abs n p z a ih =>
    cases b with
    | abs b => exact (ih b l.under d.under).abs
    | fill h => exact (Stamp.abs a).mark c h l
  | app a k i j =>
    cases b with
    | app y z => exact (i y l.left d.left).app (j z l.right d.right)
    | fill h => exact (Stamp.app a k).mark c h l

theorem sameAtReturn (c : Recurrent t) (l : Absent t p) (r : Absent t q)
    (h : Agrees n p q t) : p ≈β q := by
  obtain ⟨_,_,_,a,b⟩ := h
  obtain ⟨_,e,g⟩ := (Stamp.all c.closed p n).run c.closed c.rigid a
  obtain ⟨_,f,k⟩ := (Stamp.all c.closed q n).run c.closed c.rigid b
  exact e.conv.trans ((g.compare k c (l.later e) (r.later f)).trans f.conv.symm)

theorem otherSide (c : Recurrent t) (l : Absent t p) (h : Agrees n p q loop) :
    Omits t q := by
  obtain ⟨_,_,_,g,k⟩ := h
  obtain ⟨_,e,rfl⟩ := frozenLoop.lift k
  refine ⟨_,_,e,?_⟩
  intro i r j a
  obtain ⟨_,d,b⟩ := frozenLoop.lift (g.cat (j.inst (put n loop)))
  exact l d (reflect frozenLoop.closed c.away c.noLoop (by rw [b]; exact a.inst c.closed _))

theorem withLoop (c : Recurrent t) (l : Omits t p) (a : Agrees n p q loop)
    (b : Agrees n p q t) : p ≈β q := by
  obtain ⟨_,_,g,h⟩ := l
  obtain ⟨_,_,j,k⟩ := otherSide c h ((g.conv.inst _).symm.trans a)
  exact g.conv.trans ((sameAtReturn (n:=n) c h k
    ((g.conv.inst _).symm.trans (b.trans (j.conv.inst _)))).trans j.conv.symm)

end FrontierResearch.Hierarchy.Permanent
