import FrontierResearch.Emit
import FrontierResearch.Divergence

/-!
Scott's undecidability argument with an explicit promise on the inputs.
The data passed to a decision program are syntax trees, never β-class names.
The fixed point uses only closed terms. -/
namespace FrontierResearch.Diagonal
open T Realizers Program Budget DeedProbe
local infixl:72 " ⬝ " => T.ap

theorem numeral : Maps num := by
  apply foldNat (f:=fun _ a => wrap 3 (v 0 ⬝ (v 1 ⬝ a ⬝ ident))) (litTree _)
  · apply Maps.lam
    exact ((litTree _).const.node (((litTree _).const.node arg.right).node
      (litTree _).const)).wraps 3
  · intros; rfl

/-- Quote the code itself, including the indices of bound variables. -/
theorem quotation : Maps tree := by
  apply foldTree (g:=fun i => wrap 4 (v 0 ⬝ (v 3 ⬝ num i ⬝ ident)))
    (f:=fun a b => wrap 4 (v 0 ⬝ (v 2 ⬝ a ⬝ ident ⬝ b ⬝ ident)))
    (h:=fun a => wrap 4 (v 0 ⬝ (v 1 ⬝ a ⬝ ident)))
  · exact ((litTree _).const.node (((litTree _).const.node numeral).node
      (litTree _).const)).wraps 4
  · apply Maps.lam
    exact ((litTree _).const.node (((((litTree _).const.node arg.left).node
      (litTree _).const).node arg.right).node (litTree _).const)).wraps 4
  · exact ((litTree _).const.node (((litTree _).const.node arg).node
      (litTree _).const)).wraps 4
  all_goals intros; rfl

theorem guardCompiler : Maps (fun t d => Rows.freeze d t) := by
  apply foldTree (g:=fun i (_ : Nat) => v i)
    (f:=fun f a d => v d ⬝ f d ⬝ (v d ⬝ a d)) (h:=fun f d => lam (f (d+1)))
  · exact Maps.lam arg.left.var
  · apply Maps.lam
    apply Maps.lam
    exact (arg.right.var.node (arg.left.left.use arg.right)).node
      (arg.right.var.node (arg.left.right.use arg.right))
  · exact Maps.lam (arg.left.use arg.right.succ).binder
  all_goals intros; rfl

theorem wrapper (xs : List T) : Maps (wrapProbe xs) := by
  have g : Maps delay := (guardCompiler.use (litNat 0).const).binder
  exact ((((litTree _).const.node g).node (litTree _).const).node (litTree _).const).binder

/-- A decider must return the Church truth value on each promised input.
There is no constraint on its behaviour outside D. -/
def Algorithm (D P : T → Prop) :=
  ∃ a, Closed a ∧ ∀ t, D t →
    (P t → a ⬝ tree t ≈β konst) ∧ (¬ P t → a ⬝ tree t ≈β second)

def Invariant (P : T → Prop) := ∀ ⦃x y⦄, Closed x → Closed y → x ≈β y → (P x ↔ P y)

theorem compute {f : T → T} (h : Maps f) :
    ∃ r, Closed r ∧ ∀ t, invoke r (tree t) ≈β tree (f t) := by
  obtain ⟨r,cl,g⟩ := h.given
  exact ⟨r,cl,fun t => (show Path 0 (invoke r (tree t)) (tree (f t)) from
    g t _ Path.nil).conv⟩

theorem yes (x y : T) : konst ⬝ x ⬝ y ≈β x := full 2 (v 1) (push y (one x))
theorem no (x y : T) : second ⬝ x ⬝ y ≈β y := full 2 (v 0) (push y (one x))

/-- A computable reduction A may change the program syntactically
as long as it preserves the answer on closed programs. -/
theorem impossible {P D A} (h : Invariant P) (ha : Maps (A : T → T))
    (covers : ∀ t, Closed t → D (A t) ∧ (P (A t) ↔ P t))
    (pos : ∃ t, Closed t ∧ P t) (neg : ∃ t, Closed t ∧ ¬ P t) :
    ¬ Algorithm D P := by
  obtain ⟨u,cu,pu⟩ := pos
  obtain ⟨v',cv,pv⟩ := neg
  rintro ⟨a,ca,test⟩
  obtain ⟨r,cr,er⟩ := compute (ha.comp (arg.node quotation))
  let g := lam (a ⬝ invoke r (v 0) ⬝ v' ⬝ u)
  let z := g ⬝ tree g
  have cg : Closed g :=
    ⟨⟨⟨Plotkin.bigger ca _,⟨Plotkin.bigger cr _,Nat.zero_lt_succ _⟩,
      Plotkin.bigger safeI.1 _⟩,Plotkin.bigger cv _⟩,Plotkin.bigger cu _⟩
  have cz : Closed z := ⟨cg,treeClosed g⟩
  have step : z ≈β a ⬝ tree (A z) ⬝ v' ⬝ u := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    simp only [sub,subInvoke,one,fixed ca,fixed cr,fixed cv,fixed cu]
    exact (((Conv.refl a).app (er g)).app (.refl _)).app (.refl _)
  obtain ⟨dom,eq⟩ := covers z cz
  obtain ⟨f,k⟩ := test _ dom
  by_cases p : P z
  · have e := step.trans ((((f (eq.mpr p)).app (.refl _)).app (.refl _)).trans (yes _ _))
    exact pv ((h cz cv e).mp p)
  · have e := step.trans ((((k (mt eq.mp p)).app (.refl _)).app (.refl _)).trans (no _ _))
    exact p ((h cz cu e).mpr pu)

open Probe Diagram Information

def AllTrue (good : T → Prop) (m : Nat) (x : T) :=
  ∀ p q, good p → good q → Solves (wrap m p) (wrap m q) x

def Enough (good : T → Prop) (m : Nat) (c : Env) (x s : T) :=
  Sufficient good m c x [s]

theorem replace {good m c x s t}
    (eq : ∀ p q, good p → good q →
      (Solves (normalized c p) (normalized c q) s ↔ Solves (normalized c p) (normalized c q) t)) :
    Enough good m c x s ↔ Enough good m c x t := by
  constructor
  · intro h p q u w a b j k obs
    apply h p q u w a b j k
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact (eq p q a b).trans ((obs _ (by simp)).trans (eq u w j k).symm)
  · intro h p q u w a b j k obs
    apply h p q u w a b j k
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact (eq p q a b).symm.trans ((obs _ (by simp)).trans (eq u w j k))

theorem enoughInvariant (good m c x) : Invariant (Enough good m c x) := by
  intro s t _ _ e
  exact replace fun _ _ _ _ => changeSides ((Conv.refl _).app e) ((Conv.refl _).app e)

theorem collapse {m c r} (hc : Markers m c) (hr : Closed r) (a : Absorbs r) {p}
    (hp : Input m p) : normalized c p ⬝ lam r ≈β r := by
  obtain ⟨i,xs,_,_,e⟩ := DeedProbe.spine hp
  let s := readings (lam r) c
  have v : s i ≈β r := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed hr]; exact .refl _
  apply (changeSides ((normalize hp hc).1.app (.refl _)) (.refl r)).mp
  apply (readBody hp.1 (s:=lam r) (c:=c) (a:=s) (fun _ _ => .refl _)).trans
  rw [e,stackMap]
  exact (stackCongr v _).trans (absorbed a _)

theorem controls {n c good x} (hc : Markers (n+1) c)
    (clean : ∀ p, good p → CleanBody (n+1) p) (f : ¬ AllTrue good (n+1) x) :
    (∃ t, Closed t ∧ Enough good (n+1) c x t) ∧
    (∃ t, Closed t ∧ ¬ Enough good (n+1) c x t) := by
  obtain ⟨s,cs,e⟩ := Probe.singleton hc x
  obtain ⟨r,cr,_,a⟩ := exampleAbsorbs
  refine ⟨⟨s,cs,fun p q u w b d j k => e.sufficient p q u w
    (clean _ b) (clean _ d) (clean _ j) (clean _ k)⟩,lam r,Plotkin.bigger cr _,?_⟩
  intro h
  apply f
  intro p q b d
  refine (h p p p q b b b d ?_).mp (.refl _)
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact iff_of_true (.refl _) ((collapse hc cr a (clean _ b).1).trans
    (collapse hc cr a (clean _ d).1).symm)

/-- Includes both clean fragments, all closed programs, deeds or just
η-free deeds. A smaller fragment may have constant original bit. -/
theorem dichotomy {n c good D x} (hc : Markers (n+1) c)
    (clean : ∀ p, good p → CleanBody (n+1) p) (domain : ∀ s, CleanDeed s → D s) :
    Algorithm D (Enough good (n+1) c x) ↔ AllTrue good (n+1) x := by
  constructor
  · intro alg
    apply Classical.byContradiction
    intro f
    obtain ⟨u,v'⟩ := controls hc clean f
    obtain ⟨xs,g⟩ := DeedProbe.common hc.closed hc.nf
    apply impossible (enoughInvariant ..) (wrapper xs) _ u v' alg
    intro t ct
    exact ⟨domain _ (isDeed ct g.1),replace fun _ _ a b =>
      sameBit hc g ct (clean _ a).1 (clean _ b).1⟩
  · intro all
    have taut (t) : Enough good (n+1) c x t :=
      fun _ _ _ _ a b d e _ => iff_of_true (all _ _ a b) (all _ _ d e)
    have closed : Closed konst := by simp [Closed,konst]
    refine ⟨lam konst,Plotkin.bigger closed _,fun t _ => ⟨fun _ => ?_,fun k => (k (taut t)).elim⟩⟩
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed closed]
    exact .refl _

theorem undecidable {n c D} (hc : Markers (n+2) c) (domain : ∀ s, CleanDeed s → D s) (x : T) :
    ¬ Algorithm D (Enough (CleanBody (n+2)) (n+2) c x) ∧
    ¬ Algorithm D (Enough (CleanInput (n+2)) (n+2) c x) := by
  obtain ⟨p,q,_,neg⟩ := Probe.controls n x
  exact ⟨fun h => neg ((dichotomy hc (fun _ a => a) domain).mp h _ _ p.body q.body),
    fun h => neg ((dichotomy hc (fun _ a => a.body) domain).mp h _ _ p q)⟩

theorem atIdentity {n c} (hc : Markers (n+2) c) :
    ¬ Algorithm CleanDeed (Enough (CleanBody (n+2)) (n+2) c ident) ∧
    ¬ Algorithm CleanDeed (Enough (CleanInput (n+2)) (n+2) c ident) :=
  undecidable hc (fun _ h => h) ident

theorem pointInvariant (m c) : Invariant (Candidate.Point Closed m c) := by
  intro x y _ _ e
  have eq (p q) : Solves (wrap m p) (wrap m q) x ↔ Solves (wrap m p) (wrap m q) y :=
    changeSides ((Conv.refl _).app e) ((Conv.refl _).app e)
  exact ⟨fun h p q u w a b d f obs =>
      (eq p q).symm.trans ((h p q u w a b d f obs).trans (eq u w)),
    fun h p q u w a b d f obs =>
      (eq p q).trans ((h p q u w a b d f obs).trans (eq u w).symm)⟩

theorem point {n c} (hc : Markers (n+2) c) :
    ¬ Algorithm Closed (Candidate.Point Closed (n+2) c) := by
  have cl : Closed loop := by simp [Closed,loop,delta]
  exact impossible (pointInvariant ..) arg (fun _ h => ⟨h,Iff.rfl⟩)
    ⟨loop,cl,Candidate.constantReturns hc ⟨0,loop,cl,.inl Rows.rigidLoop,rfl⟩⟩
    ⟨ident,safeI.1,Candidate.headLoss hc safeI.1 (Candidate.headOfNormal safeI.1 safeI.2.1)⟩

theorem unaryTrue {r} (h : Absorbs r) : AllTrue (CleanBody 1) 1 r := by
  have oneBody {p} (j : CleanBody 1 p) : sub (row 0 r) p ≈β r := by
    obtain ⟨i,xs,hi,_,e⟩ := DeedProbe.spine j.1
    have z : i = 0 := by omega
    rw [e,z,stackMap]
    exact absorbed h _
  exact fun _ _ a b => originalRow.mpr ((oneBody a).trans (oneBody b).symm)

theorem unaryFalse : ¬ AllTrue (CleanInput 1) 1 ident := by
  intro h
  have a : CleanInput 1 (v 0) := by simp [CleanInput,Input,Neutral,Head]
  have b : CleanInput 1 (v 0 ⬝ konst) := by simp [CleanInput,Input,Neutral,Head,konst]
  have g : ident ≈β ident ⬝ konst := originalRow.mp (h _ _ a b)
  have e := uniqueNF safeI.2.1 (show Normal konst by simp [konst])
    (g.trans (Rows.identity _))
  contradiction

theorem unaryControls {D c} (hc : Markers 1 c) (domain : ∀ s, CleanDeed s → D s) :
    (∃ r, Closed r ∧ Algorithm D (Enough (CleanBody 1) 1 c r)) ∧
    ¬ Algorithm D (Enough (CleanInput 1) 1 c ident) := by
  obtain ⟨r,cl,_,e⟩ := exampleAbsorbs
  exact ⟨⟨r,cl,(dichotomy hc (fun _ j => j) domain).mpr (unaryTrue e)⟩,
    fun h => unaryFalse ((dichotomy hc (fun _ j => j.body) domain).mp h)⟩

end FrontierResearch.Diagonal
