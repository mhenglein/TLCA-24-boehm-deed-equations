import FrontierResearch.Hierarchy.PointStack

/-! A tape has a live vertex, a list of earlier vertices and a
final copy of the last one. Two choices of centre differ by a
finite string of reversible transitions. -/
namespace FrontierResearch.Hierarchy.Slide
open T Trace Layer
local infixl:72 " ⬝ " => T.ap

structure Action where
  act : Nat → T → T
  inst : ∀ {d m σ}, Above d m σ → ∀ x, sub σ (act d x) = act m (sub σ x)
  congr : ∀ {d x y}, x ≈β y → act d x ≈β act d y

instance : CoeFun Action (fun _ => Nat → T → T) := ⟨Action.act⟩

structure Sem where
  y : T
  entry : Action
  left : Action
  right : Action
  suffix : Nat → Stack
  slide : ∀ {d m σ}, Above d m σ → (suffix d).map (sub σ) = suffix m
  inj : ∀ {d x z}, entry d x ≈β entry d z → x ≈β z
  turn : ∀ {d t}, left d (right d (entry d t)) ≈β entry d t →
    ∃ u, right d (entry d t) ≈β entry d u ∧ over d y ⬝ u ≈β run (over d y ⬝ t) (suffix d)

inductive Following (c : Sem) (d : Nat) : T → Stack → T → Prop
  | stop {x z} : x ≈β z → Following c d x [] z
  | next {x u l z} : c.right d x ≈β u → Following c d u l z →
      Following c d x (u :: l) z

def Longer (c : Sem) (d : Nat) (l : Stack) (z : T) (r : Stack) (w : T) :=
  ∃ s, Same (l ++ s) r ∧ Following c d z s w

inductive Cut (c : Sem) (d : Nat) : T → Stack → T → Stack → T → Prop
  | here {x l z t} : x ≈β c.entry d t → Following c d x l z → Cut c d x l z [] t
  | before {x u l z r t} : x ≈β c.left d u → Cut c d u l z r t →
      Cut c d x (u :: l) z (c.suffix d ++ r) t

variable {c : Sem} {d m : Nat} {x y z w p q u t : T} {l r s a b : Stack} {σ : Env}

theorem Following.inst (h : Following c d x l z) (g : Above d m σ) :
    Following c m (sub σ x) (l.map (sub σ)) (sub σ z) := by
  induction h with
  | stop e => exact .stop (e.inst _)
  | next e _ ih =>
    refine .next ?_ ih
    rw [← c.right.inst g]
    exact e.inst _

theorem Cut.inst (h : Cut c d x l z r t) (g : Above d m σ) :
    Cut c m (sub σ x) (l.map (sub σ)) (sub σ z) (r.map (sub σ)) (sub σ t) := by
  induction h with
  | here e v =>
    apply Cut.here _ (v.inst g)
    rw [← c.entry.inst g]
    exact e.inst _
  | before e _ ih =>
    rw [List.map_append,c.slide g]
    apply Cut.before _ ih
    rw [← c.left.inst g]
    exact e.inst _

theorem Following.change (h : Following c d x l z) (f : x ≈β y) (i : Same l r) (g : z ≈β w) :
    Following c d y r w := by
  induction h generalizing y r with
  | stop e => cases i; exact .stop (f.symm.trans (e.trans g))
  | next e _ ih =>
    cases i with
    | cons j v => exact .next ((c.right.congr f.symm).trans (e.trans j)) (ih j v g)

theorem Following.chain (h : Following c d x l z) (f : Following c d z r w) :
    Following c d x (l ++ r) w := by
  induction h with
  | stop e => exact f.change e.symm (.refl _) (.refl _)
  | next e _ ih => exact .next e (ih f)

theorem Longer.same (h : Same l r) (f : z ≈β w) : Longer c d l z r w :=
  ⟨[],by simpa using h, .stop f⟩

theorem Longer.cons (h : Longer c d l z r w) (f : x ≈β y) :
    Longer c d (x::l) z (y::r) w := by
  obtain ⟨_,j,g⟩ := h
  exact ⟨_,.cons f j,g⟩

theorem Cut.longer (h : Cut c d x l z a t) (f : x ≈β y) (i : Longer c d l z r w) :
    Cut c d y r w a t := by
  obtain ⟨s,j,g⟩ := i
  induction h generalizing y r with
  | here e v => exact .here (f.symm.trans e) ((v.chain g).change f j (.refl _))
  | before e _ ih =>
    cases j with
    | cons k b => exact .before (f.symm.trans (e.trans (c.left.congr k))) (ih k b g)

theorem Cut.fromStart (h : Cut c d x l z a u) (f : x ≈β c.entry d t)
    (g : Following c d x l z) : Compatible [] (over d c.y ⬝ t) a (over d c.y ⬝ u) := by
  induction h generalizing t with
  | here e _ => exact .full ((Conv.refl _).app (c.inj (f.symm.trans e)))
  | before e _ ih =>
    cases g with
    | next j b =>
      have r := (c.right.congr f.symm).trans j
      obtain ⟨_,k,h⟩ := c.turn ((c.left.congr r).trans (e.symm.trans f))
      exact (ih (r.symm.trans k) b).delay h

theorem Cut.compare (h : Cut c d x l z a t) (g : Cut c d x l z b u) :
    Compatible a (over d c.y ⬝ t) b (over d c.y ⬝ u) := by
  induction h generalizing b with
  | here e v => exact g.fromStart e v
  | before e h ih =>
    cases g with
    | here f j => exact (Cut.fromStart (.before e h) f j).symm
    | before _ w => exact (ih w).add _

end FrontierResearch.Hierarchy.Slide
