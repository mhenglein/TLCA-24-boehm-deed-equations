import FrontierResearch.SimpleGeneral.Literal
import FrontierResearch.SimpleGeneral.Parse
import FrontierResearch.SimpleGeneral.Pin

/-! After a successful trial, read x as a neutral display and d as I.
Keep enough head information to allow the result as an argument of u. -/
namespace FrontierResearch.SimpleGeneral
open T Trace Rows Plotkin Hierarchy
local infixl:72 " ⬝ " => T.ap

open Hierarchy.Layer
open OpenLaw (pairCongr)

variable {d : Reader} {i j k n : Nat} {p q r s t u x y : T}

theorem Mark.raise (a : Mark d i p q) (k : Nat) :
    Mark d (i+k) (over k p) (over k q) :=
  a.rename (by intro n; simp [Nat.add_assoc]) (fun _ h => Nat.add_lt_add_right h k)

def Keeps (d : Reader) (i : Nat) (t x y : T) :=
  ∃ p q, Mark d i p q ∧ x ≈β p ∧ y ≈β q ∧ (Head t → Head p)

theorem Keeps.shows (a : Keeps d i t p q) : Shows d i p q := by
  obtain ⟨_,_,m,h,g,_⟩ := a
  exact ⟨_,_,m,h,g⟩

theorem Keeps.atom (a : Mark d i p q) (h : Head p) : Keeps d i t p q :=
  ⟨_,_,a,.refl _,.refl _,fun _ => h⟩

theorem Keeps.change (a : Keeps d i t p q) (l : x ≈β p) (r : y ≈β q) :
    Keeps d i t x y := by
  obtain ⟨_,_,m,h,g,c⟩ := a
  exact ⟨_,_,m,l.trans h,r.trans g,c⟩

theorem Keeps.abs (a : Keeps d (i+1) t p q) : Keeps d i (lam t) (lam p) (lam q) := by
  obtain ⟨_,_,m,h,g⟩ := a.shows.abs
  exact ⟨_,_,m,h,g,fun e => (e _ rfl).elim⟩

theorem Keeps.app (a : Keeps d i t p q) (l : Head t) (b : Shows d i r s) :
    Keeps d i u (p ⬝ r) (q ⬝ s) := by
  obtain ⟨_,_,m,h,g,c⟩ := a
  obtain ⟨_,_,f,w,z⟩ := b
  exact ⟨_,_,.app m (c l) f,h.app w,g.app z,fun _ => headAp _ _⟩

theorem Keeps.use (a : Keeps d i t p q) (l : Head t) :
    Keeps d i u (v i ⬝ p) (v i ⬝ q) := by
  obtain ⟨_,_,m,h,g,c⟩ := a
  exact ⟨_,_,.use m (c l),(Conv.refl _).app h,(Conv.refl _).app g,fun _ => headAp _ _⟩

theorem Keeps.node {a b f g} (l : Shows d i p q) (m : Shows d i r s)
    (c : Shows d i a b) (j : Shows d i f g) :
    Keeps d i t (call d.x p r a f) (call d.x q s b g) := by
  obtain ⟨_,_,l,h,h'⟩ := l
  obtain ⟨_,_,m,g,g'⟩ := m
  obtain ⟨_,_,c,w,w'⟩ := c
  obtain ⟨_,_,j,z,z'⟩ := j
  exact ⟨_,_,.node l m c j,callCongr h g w z,callCongr h' g' w' z',fun _ => headAp _ _⟩

/-- The data payload evaluates to X. Represent X by its completed
four-argument display. The entire result still has neutral head. -/
theorem Mark.readPacket (a : Mark d i p q) (h : Head p) (k) :
    Keeps d (i+k) t (sub (plug k p ident) (v (k+1) ⬝ pack d.h (v k)))
      (sub (plug k q ident) (v (k+1) ⬝ pack d.h (v k))) := by
  obtain ⟨_,_,m,g,l⟩ := d.shows (i+k)
  have f : Shows d (i+k) (pack d.h ident) (pack d.h ident) :=
    ((markI d _).pair m).showing.change
      (d.packet.trans (pairCongr (.refl _) g)) (d.packet.trans (pairCongr (.refl _) l))
  simp only [sub,subPack,plugData,plugOp,overClosed DeedProbe.safeI.1,fixed d.ch]
  exact (Keeps.atom (t:=v (k+1)) (a.raise k) (renHead h _)).app (headV _) f

def TestEq (d : Reader) (k : Nat) (t : T) :=
  sub (trial d k 2) t ≈β sub (trial d k 3) t

def Stable (d : Reader) (i k : Nat) (p q t u : T) :=
  TestEq d k u ∧ Keeps d (i+k) t (sub (plug k p ident) t) (sub (plug k q ident) u)

theorem Stable.app (a : Stable d i k p q t u) (h : Head t)
    (b : Stable d i k p q x y) : Stable d i k p q (t ⬝ x) (u ⬝ y) :=
  ⟨a.1.app b.1,a.2.app h b.2.shows⟩

theorem Mark.opStable (a : Mark d i p q) (h : Head p) (k) :
    Stable d i k p q (v (k+1)) (v (k+1)) := by
  simp only [Stable,TestEq,sub,trialOp,plugOp]
  exact ⟨.refl _,Keeps.atom (a.raise _) (renHead h _)⟩

theorem Mark.nameStable (a : Mark d i p q) (h : Head p) (m : j ≠ i+2+k)
    (e : TestEq d k (v j)) : Stable d i k p q (v j) (v j) := by
  rcases plugCases j k with l|rfl|rfl|⟨j,rfl⟩
  · refine ⟨e,?_⟩
    simp only [sub,plugLocal l]
    exact .atom (.name (by omega)) (headV _)
  · rw [TestEq,sub,sub,trialData,trialData] at e
    exact absurd (tagEq e) (by decide)
  · exact a.opStable h _
  · refine ⟨e,?_⟩
    simp only [sub,plugOuter]
    exact .atom (.name (by omega)) (headV _)

theorem Mark.packetStable (a : Mark d i p q) (h : Head p) (k) :
    Stable d i k p q (v (k+1) ⬝ pack d.h (v k)) (v (k+1) ⬝ pack d.h (v k)) := by
  refine ⟨?_,a.readPacket h k⟩
  simp only [TestEq,sub,subPack,fixed d.ch,trialData,trialOp]
  exact packsAgree _

theorem Mark.firstArg (a : Mark d i p q) (h : Head p)
    (m : Mark d (i+2+k) t u) (e : TestEq d k (v (k+1) ⬝ t))
    (ih : TestEq d k t → Stable d i k p q t u) :
    Stable d i k p q (v (k+1) ⬝ t) (v (k+1) ⬝ u) := by
  have b : k+1 < i+2+k := by omega
  simp only [TestEq,sub,trialOp] at e
  rcases (testIff ..).mp e with f | ⟨f,_⟩ | ⟨f,_⟩
  · exact (a.opStable h _).app (headV _) (ih f)
  · obtain ⟨rfl,rfl⟩ := m.packet b (by decide) f
    exact a.packetStable h _
  · obtain ⟨rfl,rfl⟩ := m.packet b (by decide) f
    exact a.packetStable h _

/-- The terminal field of a reader node cannot change from I to L
between the two trials. Either endpoint would already fix the field. -/
theorem Mark.noTerminal (m : Mark d n t u) (b : k+1 < n)
    (e : Merge.Across ident (lam ident) (sub (trial d k 2) t) (sub (trial d k 3) t)) :
    False := by
  rcases e with ⟨l,r⟩ | ⟨r,l⟩
  · rw [(m.literalI b l).1,fixed DeedProbe.safeI.1] at r
    exact diffIL r
  · rw [(m.literalI b l).1,fixed DeedProbe.safeI.1] at r
    exact diffIL r

/-- One induction gives both the successful test after splitting
and the paired reading at an arbitrary neutral operator. -/
theorem Mark.replay (m : Mark d n t u) (level : n = i+2+k)
    (a : Mark d i p q) (h : Head p) (e : TestEq d k t) : Stable d i k p q t u := by
  induction m generalizing k with
  | name l => exact a.nameStable h (level ▸ l) e
  | signal =>
    subst level
    simp only [Stable,TestEq,sub,trial,plugOuter,show i+2+k+1 = i+1+2+k by omega,
      fixed DeedProbe.safeI.1]
    rw [show i+1+k = i+k+1 by omega]
    exact ⟨.refl _,Keeps.atom .signal (headAp _ _)⟩
  | use _ l ih =>
    subst level
    simp only [TestEq,sub,trial,plugOuter] at e
    obtain ⟨f,g⟩ := ih rfl (cancel (rigidVar _) (rigidVar _) e).2
    simp only [Stable,TestEq,sub,trial,plugOuter]
    exact ⟨(Conv.refl _).app f,g.use l⟩
  | abs _ ih =>
    have v := ih (k:=k+1) (by omega) ((wrap_iff 1 _ _).mp e)
    exact ⟨v.1.abs,v.2.abs⟩
  | @app _ f f' _ _ op l arg left right =>
    subst level
    by_cases z : f = v (k+1)
    · obtain ⟨rfl,rfl,_⟩ := op.eqVar (by rw [z]; exact .refl _ : f ≈β v (k+1))
      exact a.firstArg h arg e (right rfl)
    · have b : k+1 < i+2+k := by omega
      obtain ⟨c,g⟩ := cancel (op.trialRigid b l z 2) (op.trialRigid b l z 3) e
      exact (left rfl c).app l (right rfl g)
  | node _ _ _ last left mid aux right =>
    simp only [TestEq,subCall] at e
    obtain ⟨c,g,l,j⟩ := d.compare e
    have f := left level c
    have w := mid level g
    have y := aux level l
    have v := right level (j.resolve_right (fun t => last.noTerminal (by omega) t.2))
    simp only [Stable,TestEq,subCall]
    exact ⟨callCongr f.1 w.1 y.1 v.1,Keeps.node f.2.shows w.2.shows y.2.shows v.2.shows⟩

theorem Mark.checks (m : Mark d i t u) (a : Mark d i p q)
    (h : Head p) (e : Checks d.h t) :
    Checks d.h u ∧ Shows d i (t ⬝ p ⬝ ident) (u ⬝ q ⬝ ident) := by
  obtain ⟨r,s,b,g⟩ := m.openTwo
  have c : TestEq d 0 r :=
    (g _ _).1.symm.trans (e.trans (g _ _).1)
  have l := b.replay (k:=0) rfl a h c
  exact ⟨(g _ _).2.trans (l.1.trans (g _ _).2.symm),
    l.2.shows.change (g _ _).1 (g _ _).2⟩

end FrontierResearch.SimpleGeneral
