import FrontierResearch.Labels
/-!
Collapse an independent neutral application to its state number.
If a binder is used, the translation keeps it used. In particular
compression cannot manufacture a new eta redex.
-/
namespace FrontierResearch.Commands
open T Observe Diagram
local infixl:72 " ⬝ " => T.ap

/-- Heights inside the interpretation count the surrounding *local*
binders. The remaining indices name terms up to beta equality. -/
def label (d i : Nat) := v (i+d)
inductive Apply (d : Nat) : T → T → T → Prop where
  | keep : (∀ i, p = v i → d ≤ i → Local d q) → Apply d p q (p ⬝ q)
  | merge : Apply d (label d i) (ren (· + d) t) (label d (transition i t))

end FrontierResearch.Commands

namespace FrontierResearch.Diagram
open T Observe Machine Universal
local infixl:72 " ⬝ " => T.ap

theorem pullShape {t d e r} (h : Shape e (ren r t)) (a : ∀ i, i < d ↔ r i < e) :
    Shape d t := by
  induction t generalizing d e r with
  | v => trivial
  | lam b ih =>
    refine ih (r:=up r) (e:=e+1) h ?_
    intro i
    cases i with
    | zero => exact iff_of_true (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    | succ i => exact (Nat.succ_lt_succ_iff).trans ((a i).trans Nat.succ_lt_succ_iff.symm)
  | ap f t l u =>
    refine ⟨l h.1 a,u h.2.1 a,?_⟩
    rintro i rfl hi
    have w : e ≤ r i := Nat.le_of_not_gt (fun v => Nat.not_lt_of_ge hi ((a _).mpr v))
    obtain ⟨y,hy,z⟩ := h.2.2 _ rfl w
    obtain ⟨j,x,rfl⟩ := occPre z
    exact ⟨j,(a _).mpr hy,x⟩

theorem lower {d t} (a : ¬ Local d t) (f : Normal t) (e : EtaFree t) (g : Shape d t) :
    ∃ u, t = ren (· + d) u ∧ Normal u ∧ EtaFree u ∧ Shape 0 u := by
  let u := ren (· - d) t
  have h : t = ren (· + d) u := by
    unfold u
    rw [renRen]
    refine (renSame ?_).symm
    intro i hi
    exact Nat.sub_add_cancel (Nat.le_of_not_gt fun j => a ⟨i,j,hi⟩)
  refine ⟨u,h,renNormal f _,freeRen e _,?_⟩
  rw [h] at g
  exact pullShape g (by intro i; simp)

theorem lifted (s : Env) (d i) : under d s (i+d) = ren (· + d) (s i) := by
  induction d with
  | zero => exact (renSame (by intros; rfl)).symm
  | succ d ih =>
    change ren Nat.succ (under d s (i+d)) = _
    rw [ih,renRen]
    rfl

theorem localSlot (s : Env) {i d} (h : i < d) : under d s i = v i := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ i => simp [under,ext,ih (i:=i) (by omega)]

theorem liftSub (s : Env) (t d) :
    sub (under d s) (ren (· + d) t) = ren (· + d) (sub s t) := by
  rw [subRen,renSub]
  simp only [lifted]

/-- Works in every sufficiently large realization, including the original
assignment of class representatives, which need not be closed. -/
def Link (a : Env) (d : Nat) (p t : T) :=
  ∃ b, ∀ n, b ≤ n → ∀ s, Implements n transition s →
    sub (under d (assign s a)) p ≈β sub (under d s) t

theorem Link.abs {a d p t} (h : Link a (d+1) p t) : Link a d (lam p) (lam t) := by
  obtain ⟨b,e⟩ := h
  exact ⟨b,fun n hn s u => (e n hn s u).abs⟩

theorem Link.app {a d p q t u} (h : Link a d p t) (j : Link a d q u) :
    Link a d (p ⬝ q) (t ⬝ u) := by
  obtain ⟨b,e⟩ := h
  obtain ⟨c,r⟩ := j
  exact ⟨max b c,fun n hn s z => (e n (by omega) s z).app (r n (by omega) s z)⟩

theorem Link.collapse {a d p i u} (h : Link a d p (v (i+d) ⬝ ren (· + d) u))
    (f : Normal u) (e : EtaFree u) (g : Shape 0 u) :
    Link a d p (v (transition i u+d)) := by
  obtain ⟨b,w⟩ := h
  obtain ⟨l,y⟩ := finiteScope u
  refine ⟨b+l+i+transition i u+depth u+1,?_⟩
  intro n hn s j
  have law := j i (by omega) u ⟨widen y (by omega),f,e,g⟩ (by omega) (by omega)
  apply Conv.trans (w n (by omega) s j)
  rw [sub,sub,sub,lifted,lifted,liftSub]
  exact law.map (ren (· + d)) (fun x => x.rename _)

/-- Local variables are still literal variables. A local occurrence
cannot be hidden inside a collapsed constant. -/
structure Copy (a : Env) (d : Nat) (p t : T) : Prop where
  normal : Normal t
  clean : EtaFree t
  plain : Shape d t
  head : Head p → Head t
  vars : ∀ i, i < d → Occurs i p → Occurs i t
  reflects : ∀ i, i < d → t = v i → p = v i
  last : ∀ i, i < d → ∀ f, t = f ⬝ v i → ∃ g, p = g ⬝ v i ∧ (Occurs i g → Occurs i f)
  named : ∀ i, t = v (i+d) → ∃ y, i = name y
  link : Link a d p t

noncomputable def copyVar (a : Env) (d i : Nat) :=
  if i < d then v i else Commands.label d (name (a (i-d)))

theorem variableCopy (a d i) : Copy a d (v i) (copyVar a d i) := by
  by_cases h : i < d
  · rw [copyVar,if_pos h]
    refine ⟨trivial,trivial,trivial,id,fun _ _ e => e,fun _ _ e => e,by intros; contradiction,by simp only [v.injEq]; intros; omega,0,?_⟩
    intro n _ s _
    rw [sub,sub,localSlot _ h,localSlot _ h]
    exact .refl _
  · obtain ⟨l,rfl⟩ : ∃ l, i = l+d := ⟨i-d,(Nat.sub_add_cancel (by omega)).symm⟩
    rw [copyVar,if_neg h,Nat.add_sub_cancel,Commands.label]
    refine ⟨trivial,trivial,trivial,by simp [Head],?_,?_,by intros; contradiction,?_,0,?_⟩
    · simp only [Occurs]; intros; omega
    · simp only [v.injEq]; intros; omega
    · intro j w
      exact ⟨a l,(Nat.add_right_cancel (v.inj w)).symm⟩
    · intro n _ s _
      rw [sub,sub,lifted,lifted]
      exact .refl _

theorem abstractionCopy {a d p t} (e : EtaFree (lam p)) (j : Copy a (d+1) p t) :
    Copy a d (lam p) (lam t) := by
  refine ⟨j.normal,?_,j.plain,fun h => (h _ rfl).elim,fun i hi => j.vars (i+1) (by omega),
    by intros; contradiction,by intros; contradiction,by intros; contradiction,j.link.abs⟩
  rw [etaAbs]
  refine ⟨j.clean,fun f eq => ?_⟩
  obtain ⟨g,h,x⟩ := j.last 0 (Nat.zero_lt_succ _) f eq
  exact x (((etaAbs p).mp e).2 g h)

theorem applicationCopy {a d p q t u} (hp : Head p) (j : Copy a d p t) (k : Copy a d q u) :
    ∃ z, Copy a d (p ⬝ q) z ∧ Commands.Apply d t u z := by
  have r := j.link.app k.link
  by_cases ordinary : ∀ i, t = v i → d ≤ i → Local d u
  · refine ⟨t ⬝ u,?_,.keep ordinary⟩
    refine ⟨⟨j.head hp,j.normal,k.normal⟩,⟨j.clean,k.clean⟩,
      ⟨j.plain,k.plain,ordinary⟩,by simp [Head],fun i hi =>
        Or.imp (j.vars i hi) (k.vars i hi),by intros; contradiction,?_,by intros; contradiction,r⟩
    intro i hi f z
    obtain ⟨rfl,w⟩ := ap.inj z
    exact ⟨p,congrArg (ap p) (k.reflects _ hi w),j.vars i hi⟩
  obtain ⟨i,bad⟩ := Classical.not_forall.mp ordinary
  have et : t = v i := Classical.byContradiction fun h => bad (fun g => (h g).elim)
  have di : d ≤ i := Nat.le_of_not_gt fun h => bad fun _ l => (Nat.not_lt_of_ge l h).elim
  have no : ¬ Local d u := fun h => bad fun _ _ => h
  obtain ⟨w,rfl,nw,ew,gw⟩ := lower no k.normal k.clean k.plain
  obtain ⟨l,rfl⟩ : ∃ l, i = l+d := ⟨i-d,(Nat.sub_add_cancel di).symm⟩
  subst t
  refine ⟨v (transition l w+d),?_,.merge⟩
  refine ⟨trivial,trivial,trivial,by simp [Head],?_,?_,by intros; contradiction,
    fun _ eq => ⟨_,(Nat.add_right_cancel (v.inj eq)).symm⟩,r.collapse nw ew gw⟩
  · intro i hi o
    rcases o with left|right
    · have e : i = l+d := j.vars i hi left
      omega
    · exact (no ⟨i,hi,k.vars _ hi right⟩).elim
  · simp only [v.injEq]; intros; omega

theorem translate {p} (h : Normal p) (e : EtaFree p) (a d) : ∃ t, Copy a d p t := by
  induction p generalizing d with
  | v i => exact ⟨_,variableCopy a d i⟩
  | lam p ih =>
    obtain ⟨t,j⟩ := ih h e.1 (d+1)
    exact ⟨_,abstractionCopy e j⟩
  | ap _ _ u w =>
    obtain ⟨t,j⟩ := u h.2.1 e.1 d
    obtain ⟨z,k⟩ := w h.2.2 e.2 d
    obtain ⟨_,g,_⟩ := applicationCopy h.1 j k
    exact ⟨_,g⟩

theorem labelOnly {t} (h : Neutral t) (a : Shape 0 t) : ∃ i, t = v i := by
  induction t with
  | v i => exact ⟨_,rfl⟩
  | lam => exact (h.1 _ rfl).elim
  | ap _ _ ih _ =>
    obtain ⟨i,e⟩ := ih ⟨h.2.1,h.2.2.1⟩ a.1
    obtain ⟨_,l,_⟩ := a.2.2 i e (Nat.zero_le _)
    omega

/-- A top-level neutral template is exactly one state. Its label
represents the original beta class even when that class diverges. -/
theorem collapse {p} (h : Neutral p) (e : EtaFree p) (a : Env) :
    ∃ b, ∀ n, b ≤ n → name (sub a p) < n ∧
      ∀ s, Implements n transition s → sub (assign s a) p ≈β s (name (sub a p)) := by
  obtain ⟨t,j⟩ := translate h.2 e a 0
  obtain ⟨i,rfl⟩ := labelOnly ⟨j.head h.1,j.normal⟩ j.plain
  obtain ⟨b,l⟩ := j.link
  have v : sub a p ≈β val i := (agrees a p).symm.trans (l b (Nat.le_refl _) val (original b))
  obtain ⟨u,rfl⟩ := j.named i rfl
  rw [names.mpr (v.trans (value u))]
  exact ⟨b+name u+1,fun n hn => ⟨by omega,l n (by omega)⟩⟩

end FrontierResearch.Diagram
