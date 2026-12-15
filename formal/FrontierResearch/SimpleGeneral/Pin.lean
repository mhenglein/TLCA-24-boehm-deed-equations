import FrontierResearch.SimpleGeneral.Reader

/-! One guard on A. An ordinary prefix hides its packet completely.
The exceptional prefix is observable only if no ordinary reading
can have the same two fields. Compare C076. -/
namespace FrontierResearch.SimpleGeneral
open T Trace Rows Plotkin Hierarchy
local infixl:72 " ⬝ " => T.ap

open Hierarchy.Layer
open OpenLaw (pairEq pairCongr)

def callback (h) := lam (lam (v 2 ⬝ v 1 ⬝ (v 1 ⬝ pack h (v 0))))
def datum (a) := v 0 ⬝ v 1 ⬝ (v 1 ⬝ target a)
def constant := lam (lam ident)

def Guard (d : Reader) (a) := Swaps a (v 1) (callback d.h) (datum a)

theorem Reader.packet (d : Reader) : pack d.h ident ≈β target d.x :=
  pairCongr (.refl _) d.force

theorem Reader.atCallback (d : Reader) (x t : T) :
    callback d.h ⬝ x ⬝ t ≈β v 0 ⬝ x ⬝ (x ⬝ pack d.h t) := by
  have u := full 2 (v 2 ⬝ v 1 ⬝ (v 1 ⬝ pack d.h (v 0))) (push t (one x))
  simp only [sub,subPack,fixed d.ch] at u
  exact u

theorem Reader.checkCallback (d : Reader) : Checks d.h (callback d.h) :=
  (d.atCallback ..).trans (((Conv.refl _).app (packsAgree _)).trans (d.atCallback ..).symm)

theorem Reader.pass (d : Reader) : Guard d d.x :=
  (d.swap ..).mpr (.inr (.inr ⟨d.checkCallback,(d.atCallback ..).trans
    ((Conv.refl _).app ((Conv.refl _).app d.packet))⟩))

namespace Pin

structure Apart (d : Reader) where
  a : T
  ca : Closed a
  ne : ¬ a ≈β d.x

/-- n is the marker z. Its neighbour n+1 denotes the free q.
The output uses the now available index n for independent data. -/
inductive Read {d : Reader} (b : Apart d) : Nat → T → T → Prop where
  | name {n i} : i < n → Read b n (v i) (v i)
  | other {n} : Read b n (v (n+1)) (v (n+1))
  | abs {n p q} : Read b (n+1) p q → Read b n (lam p) (lam q)
  | app {n p q r t} : Read b n p q → Read b n r t → Read b n (p ⬝ r) (q ⬝ t)
  | inside {n x y t} : y ≈β x ⬝ pack d.h t → Read b n (v n ⬝ x ⬝ y) ident
  | outside {n x y} : x ≈β v (n+1) → y ≈β v (n+1) ⬝ target b.a →
      Read b n (v n ⬝ x ⬝ y) (v n)

variable {d : Reader} {b : Apart d} {n m i : Nat} {p q r s t u : T}

theorem Apart.conflict (b : Apart d) (g : s ≈β r ⬝ pack d.h t)
    (i : r ≈β v (n+1)) (j : s ≈β v (n+1) ⬝ target b.a) : False := by
  have e := ((i.app (.refl _)).symm.trans g.symm).trans j
  obtain ⟨l,w⟩ := pairEq (cancel (rigidVar _) (rigidVar _) e).2
  have h : payload d.h t ≈β payload d.h ident :=
    ((l.app (.refl _)).app l).app (.refl _)
  exact b.ne (w.symm.trans (h.trans d.force))

theorem Read.noPrefix (j : Read b n (v n ⬝ r) q) : False := by
  cases j with
  | app h _ => cases h <;> omega

theorem Read.unique (j : Read b n p q) (k : Read b n p t) : q = t := by
  induction j generalizing t with
  | name => cases k <;> rfl
  | other => cases k <;> rfl
  | abs _ ih => cases k with | abs k => rw [ih k]
  | app f _ l r =>
    cases k with
    | app x y => rw [l x,r y]
    | inside | outside => exact f.noPrefix.elim
  | inside e =>
    cases k with
    | app g _ => exact g.noPrefix.elim
    | inside => rfl
    | outside a u => exact (b.conflict e a u).elim
  | outside a u =>
    cases k with
    | app g _ => exact g.noPrefix.elim
    | inside e => exact (b.conflict e a u).elim
    | outside => rfl

theorem Read.rename (h : Read b n p q) {f : Nat → Nat}
    (mark : Higher n m f) (a : ∀ i, i < n → f i < m) : Read b m (ren f p) (ren f q) := by
  have eq (g t) : ren g t = sub (fun i => v (g i)) t := by simpa using renSub t g v
  induction h generalizing m f with
  | name i => exact .name (a _ i)
  | other => simp only [ren,mark.next.atMark]; exact .other
  | abs _ ih =>
    apply Read.abs
    apply ih (f:=up f) mark.more
    intro i j
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (a i (Nat.lt_of_succ_lt_succ j))
  | app _ _ l r => exact .app (l mark a) (r mark a)
  | inside e =>
    simp only [eq,sub,mark.atMark,fixed DeedProbe.safeI.1]
    apply Read.inside
    simpa only [sub,subPack,fixed d.ch] using e.inst (fun i => v (f i))
  | outside i e =>
    simp only [eq,sub,mark.atMark]
    apply Read.outside
    · simpa only [sub,mark.next.atMark] using i.inst (fun i => v (f i))
    · simpa only [sub,mark.next.atMark,target,subPair,fixed b.ca,fixed DeedProbe.safeI.1]
        using e.inst (fun i => v (f i))

theorem Read.subst (h : Read b n p q) {σ τ : Env} (mark : Above n m σ)
    (out : Above n m τ) (a : ∀ i, i < n → Read b m (σ i) (τ i)) :
    Read b m (sub σ p) (sub τ q) := by
  induction h generalizing m σ τ with
  | name i => exact a _ i
  | other => simp only [sub,mark.next.atMark,out.next.atMark]; exact .other
  | abs _ ih =>
    apply Read.abs
    apply ih (σ:=ext σ) (τ:=ext τ) mark.more out.more
    intro i j
    cases i with
    | zero => exact .name (Nat.zero_lt_succ _)
    | succ i =>
      exact (a i (Nat.lt_of_succ_lt_succ j)).rename (f:=Nat.succ) (higherSucc m)
        (fun _ h => Nat.succ_lt_succ h)
  | app _ _ l r => exact .app (l mark out a) (r mark out a)
  | inside e =>
    simp only [sub,mark.atMark,fixed DeedProbe.safeI.1]
    apply Read.inside
    simpa only [sub,subPack,fixed d.ch] using e.inst σ
  | outside i e =>
    simp only [sub,mark.atMark,out.atMark]
    apply Read.outside
    · simpa only [sub,mark.next.atMark] using i.inst σ
    · simpa only [sub,mark.next.atMark,target,subPair,fixed b.ca,fixed DeedProbe.safeI.1]
        using e.inst σ

theorem Read.beta (f : Read b (n+1) p q) (j : Read b n r s) :
    Read b n (sub (one r) p) (sub (one s) q) := by
  apply f.subst (σ:=one r) (τ:=one s) (m:=n) (aboveOne _ _) (aboveOne _ _)
  intro i l
  cases i with
  | zero => exact j
  | succ i => exact .name (Nat.lt_of_succ_lt_succ l)

theorem Read.step (h : Read b n p q) (j : Par p r) : ∃ s, Read b n r s ∧ Par q s := by
  induction h generalizing r with
  | name a => cases j; exact ⟨_,.name a,.var _⟩
  | other => cases j; exact ⟨_,.other,.var _⟩
  | abs _ ih =>
    cases j with
    | abs j =>
      obtain ⟨_,g,k⟩ := ih j
      exact ⟨_,.abs g,.abs k⟩
  | app hx _ l r =>
    cases j with
    | app x y =>
      obtain ⟨_,f,g⟩ := l x
      obtain ⟨_,h,k⟩ := r y
      exact ⟨_,.app f h,.app g k⟩
    | beta x y =>
      obtain ⟨_,f,g⟩ := l (.abs x)
      obtain ⟨_,h,k⟩ := r y
      cases hx
      cases f with
      | abs f =>
        cases g with
        | abs g => exact ⟨_,f.beta h,.beta g k⟩
  | inside e =>
    cases j with
    | app x y =>
      cases x with
      | app a t =>
        cases a
        exact ⟨_,.inside (y.conv.symm.trans (e.trans (t.conv.app (.refl _)))),idle _⟩
  | outside i e =>
    cases j with
    | app x y =>
      cases x with
      | app a t =>
        cases a
        exact ⟨_,.outside (t.conv.symm.trans i) (y.conv.symm.trans e),idle _⟩

theorem Read.run (h : Read b n p q) (j : Run i p r) : ∃ s, Read b n r s ∧ Run i q s := by
  induction j generalizing q with
  | nil => exact ⟨_,h,.nil⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.step a
    obtain ⟨_,w,z⟩ := ih u
    exact ⟨_,w,.step v z⟩

theorem Read.reflect (h : Read b n p q) (k : Read b n r s) (e : p ≈β r) : q ≈β s := by
  obtain ⟨_,_,_,l,g⟩ := e
  obtain ⟨_,a,b⟩ := h.run l
  obtain ⟨_,u,v⟩ := k.run g
  cases a.unique u
  exact b.conv.trans v.conv.symm

theorem Read.plain (h : Scope n p) : Read b n p p := by
  induction p generalizing n with
  | v => exact .name h
  | lam _ ih => exact .abs (ih h)
  | ap _ _ l r => exact .app (l h.1) (r h.2)

theorem independent (b : Apart d) (h : Guard d b.a) (x y) :
    Swaps b.a x constant y := by
  have c : Read b 0 (callback d.h) constant := .abs (.abs (.inside (.refl _)))
  have w : Read b 0 (datum b.a) (v 0) := .outside (.refl _) (.refl _)
  have t := (((Read.plain (b:=b) b.ca).app .other).app c).app w
  have j := (t.app (.plain DeedProbe.safeI.1)).reflect
    (t.app (.plain (show Closed (lam ident) from bigger DeedProbe.safeI.1 1))) h
  have e := j.inst (push y (one x))
  simp only [sub,fixed b.ca] at e
  exact e

end Pin

theorem pin {d : Reader} {a : T} (ca : Closed a) (g : Guard d a) :
    a ≈β d.x ∨ ∀ x y, Swaps a x constant y := by
  by_cases e : a ≈β d.x
  · exact .inl e
  · exact .inr (Pin.independent ⟨a,ca,e⟩ g)

end FrontierResearch.SimpleGeneral
