import FrontierResearch.Gate
import FrontierResearch.Rows

/-! A pure lambda term implementing the quotient by a single pair
of arbitrary open parameters. -/
namespace FrontierResearch.Hierarchy.Merge
open T Budget Rows
local infixl:72 " ⬝ " => T.ap

def cell (x z) := tag 0 ⬝ x ⬝ z
def pushF (d r x z) := d ⬝ d ⬝ r ⬝ x ⬝ z ⬝ ident
def pushG (d s) := d ⬝ d ⬝ s ⬝ ident
def progF := wrap 4 (v 0 ⬝ pushF (v 4) (v 3) (v 3) (cell (v 2) (v 1)))
def progG := wrap 2 (v 0 ⬝ cell (v 1) (pushG (v 2) (v 1)))
def fstCall := pushF (Budget.gate progF)
def sndCall := pushG (Budget.gate progG)
def merge (r s x) := fstCall r x (sndCall s)

theorem subMerge (σ r s x) :
    sub σ (merge r s x) = merge (sub σ r) (sub σ s) (sub σ x) := by
  simp only [merge,fstCall,sndCall,pushF,pushG,sub,fixed (gateData _).1]
  rfl

theorem openF (r x z) :
    Path 0 (result progF ⬝ r ⬝ x ⬝ z ⬝ ident)
      (fstCall r r (cell x z)) := by
  let a := push ident (push z (push x (one r)))
  have j := deliver 3 (pushF (v 4) (v 3) (v 3) (cell (v 2) (v 1)))
    (fun _ => Budget.gate progF) a
  simp only [pushF,cell,sub,fixed (tagClosed _)] at j
  exact joinFree j (Budget.identity _)

theorem openG (s) :
    Path 0 (result progG ⬝ s ⬝ ident) (cell s (sndCall s)) := by
  have j := deliver 1 (cell (v 1) (pushG (v 2) (v 1)))
    (fun _ => Budget.gate progG) (push ident (one s))
  simp only [pushG,cell,sub,fixed (tagClosed _)] at j
  exact joinFree j (Budget.identity _)

theorem expandF (r x z) : fstCall r x z ≈β fstCall r r (cell x z) :=
  (((((release progF).app r).app x).app z).app ident).conv.trans (openF ..).conv

theorem expandG (s) : sndCall s ≈β cell s (sndCall s) :=
  (((release progG).app s).app ident).conv.trans (openG _).conv

theorem identify (r s) : merge r s r ≈β merge r s s :=
  (((Conv.refl _).app (expandG s)).app (.refl _)).trans (expandF r s (sndCall s)).symm

theorem congrData (r s) {x y} (e : x ≈β y) : merge r s x ≈β merge r s y :=
  (((Conv.refl _).app e).app (.refl _)).app (.refl _)

inductive Weight (r s : T) (f : T → Int) : T → Int → Prop where
  | left {u x z w} : u ≈β r → Weight r s f z w →
      Weight r s f (fstCall u x z) (f x + w)
  | right {v} : v ≈β s → Weight r s f (sndCall v) 0
  | cell {x z w} : Weight r s f z w → Weight r s f (Merge.cell x z) (f x - f r + w)

variable {r s : T} {f : T → Int}

theorem Weight.unique {t u v} (h : Weight r s f t u) (k : Weight r s f t v) : u = v := by
  induction h generalizing v with
  | left _ _ ih =>
    cases k with
    | left _ j => rw [ih j]
  | right => cases k; rfl
  | cell _ ih =>
    cases k with
    | cell j => rw [ih j]

theorem Weight.atWeight {t u v} (h : Weight r s f t u) (e : u = v) : Weight r s f t v :=
  e ▸ h

theorem Weight.finish (stable : ∀ {a b}, a ≈β b → f a = f b) (eq : f r = f s)
    {p v w q} (h : Weight r s f p v) (step : Step w p q) :
    ∃ t, Path 0 q t ∧ (w = false → q = t) ∧ Weight r s f t v := by
  induction h generalizing q with
  | @left u x z k d _ ih =>
    cases step with
    | app j i =>
      rw [still (p:=ident) trivial i.par]
      cases j with
      | app j a =>
        cases j with
        | @app _ _ _ y j b =>
          cases j with
          | @app _ _ _ u' l c =>
            obtain ⟨t,p,e,g⟩ := ih a
            have same := c.par.conv.symm.trans d
            rw [stable b.par.conv]
            rcases opened l with rfl|⟨rfl,path⟩
            · exact ⟨_,(p.arg _).app _,
                fun z => congrArg (fstCall _ _) (e z),.left same g⟩
            · refine ⟨_,joinFree ((((path.app _).app _).app _).app _)
                (joinFree ((p.arg _).app _) (openF ..)),by simp,?_⟩
              have j := stable same
              exact (Weight.left (x:=u') same (Weight.cell (x:=y) g)).atWeight (by omega)
  | right d =>
    cases step with
    | app j i =>
      rw [still (p:=ident) trivial i.par]
      cases j with
      | @app _ _ _ v' l c =>
        have same := c.par.conv.symm.trans d
        rcases opened l with rfl|⟨rfl,path⟩
        · exact ⟨_,.nil,fun _ => rfl,.right same⟩
        · refine ⟨_,joinFree ((path.app _).app _) (openG _),by simp,?_⟩
          have a := Weight.cell (f:=f) (r:=r) (x:=v') (Weight.right same)
          have u := stable same
          exact a.atWeight (by omega)
  | cell _ ih =>
    cases step with
    | app j a =>
      cases j with
      | app l b =>
        rw [tagStill l.par,stable b.par.conv]
        obtain ⟨t,p,e,g⟩ := ih a
        exact ⟨_,p.arg _,fun z => congrArg (Merge.cell _) (e z),.cell g⟩

theorem preserve (stable : ∀ {a b}, a ≈β b → f a = f b) (eq : f r = f s)
    {x y} (e : merge r s x ≈β merge r s y) : f x = f y := by
  let P (v) := fun t => Weight r s f t v
  have complete (v) : Completes (P v) := by
    intro a b h k
    obtain ⟨_,p,_,g⟩ := h.finish stable eq (Budget.unrestricted k)
    exact ⟨_,p,g⟩
  have kept (v) : Kept (P v) := by
    intro a b h k
    obtain ⟨_,_,p,g⟩ := h.finish stable eq k
    exact (p rfl).symm ▸ g
  have init (z) : P (f z) (merge r s z) :=
    (Weight.left (.refl _) (.right (.refl _))).atWeight (Int.add_zero _)
  obtain ⟨_,g,h⟩ := projectEqual (complete _) (complete _) (kept _) (kept _) (init x) (init y) e
  exact Weight.unique g h

def Across (r s x y : T) := (x ≈β r ∧ y ≈β s) ∨ (x ≈β s ∧ y ≈β r)

theorem mergeIff (r s x y) :
    merge r s x ≈β merge r s y ↔ x ≈β y ∨ Across r s x y := by
  classical
  constructor
  · intro e
    let Hit z := x ≈β z ∨ Across r s x z
    let f (z) : Int := if Hit z then 1 else 0
    have stable {a b} (h : a ≈β b) : f a = f b := by
      have eq : Hit a ↔ Hit b := by
        simp only [Hit,Across,changeSides (Conv.refl x) h,changeSides h (Conv.refl s),
          changeSides h (Conv.refl r)]
      simp only [f,eq]
    have eq : Hit r ↔ Hit s := by
      unfold Hit Across
      exact ⟨fun h => h.elim (fun i => .inr (.inl ⟨i,.refl _⟩))
        (fun j => j.elim (fun d => .inr (.inl ⟨d.1,.refl _⟩)) (fun d => .inl d.1)),
        fun h => h.elim (fun i => .inr (.inr ⟨i,.refl _⟩))
        (fun j => j.elim (fun d => .inl d.1) (fun d => .inr (.inr ⟨d.1,.refl _⟩)))⟩
    have g := preserve (f:=f) stable (by simp only [f,eq]) e
    show Hit y
    apply Classical.byContradiction
    intro bad
    have yes : Hit x := .inl (.refl _)
    simp [f,yes,bad] at g
  · rintro (d|⟨j,k⟩|⟨j,k⟩)
    · exact congrData _ _ d
    · exact (congrData _ _ j).trans ((identify r s).trans (congrData _ _ k.symm))
    · exact (congrData _ _ j).trans ((identify r s).symm.trans (congrData _ _ k.symm))

def left (x : T) := tag 0 ⬝ x
def right (x : T) := tag 1 ⬝ x

theorem apart (x y) : ¬ left x ≈β right y := by
  intro e
  have d := (cancel (rigidApp rigidLoop _) (rigidApp rigidLoop _) e).1
  have g := (cancel rigidLoop rigidLoop d).2
  have z := uniqueNF (p:=tower 0) (q:=tower 1) trivial trivial g
  contradiction

theorem label (i x y) : tag i ⬝ x ≈β tag i ⬝ y ↔ x ≈β y :=
  ⟨fun h => (cancel (rigidApp rigidLoop _) (rigidApp rigidLoop _) h).2,
    fun e => (Conv.refl _).app e⟩

def mark (r p x) := merge (left p) (right r) (left x)
def key (r p s) := merge (left p) (right r) (right s)

theorem markIff (r p x y) : mark r p x ≈β mark r p y ↔ x ≈β y := by
  simp only [mark,mergeIff,Across,apart,and_false,false_and,or_false]
  exact label 0 x y

theorem keyIff (r p x s) : mark r p x ≈β key r p s ↔ x ≈β p ∧ r ≈β s := by
  simp only [mark,key,mergeIff,Across,apart,false_and,or_false,false_or]
  rw [left,left,right,right,label,label]
  exact ⟨fun ⟨h,j⟩ => ⟨h,j.symm⟩,fun ⟨h,j⟩ => ⟨h,j.symm⟩⟩

/-- Identify p with q if and only if r and s agree, modulo the
reflexive case. Inputs may coincide with any of these parameters. -/
def whenEqual (r s p q x) := merge (mark r p q) (key r p s) (mark r p x)

theorem condition (r s p q x y) :
    whenEqual r s p q x ≈β whenEqual r s p q y ↔
      x ≈β y ∨ (r ≈β s ∧ Across p q x y) := by
  simp only [whenEqual,mergeIff,Across,markIff,keyIff]
  constructor
  · rintro (d|⟨u,w,z⟩|⟨⟨u,z⟩,w⟩)
    · exact .inl d
    · exact .inr ⟨z,.inr ⟨u,w⟩⟩
    · exact .inr ⟨z,.inl ⟨u,w⟩⟩
  · rintro (d|⟨z,⟨u,w⟩|⟨u,w⟩⟩)
    · exact .inl d
    · exact .inr (.inr ⟨⟨u,z⟩,w⟩)
    · exact .inr (.inl ⟨u,w,z⟩)

theorem subWhenEqual (σ r s p q x) : sub σ (whenEqual r s p q x) =
    whenEqual (sub σ r) (sub σ s) (sub σ p) (sub σ q) (sub σ x) := by
  simp only [whenEqual,mark,key,left,right,subMerge,sub,fixed (tagClosed _)]



/-- Each canonical snapshot of an initial merge still contains the
left parameter at the outer F and the right one at the innermost G. -/
inductive Chain (s : T) : T → Prop where
  | base {u} : u ≈β s → Chain s (sndCall u)
  | step {x z} : Chain s z → Chain s (cell x z)

inductive Keeps (r s : T) : T → Prop where
  | head {u x z} : u ≈β r → Chain s z → Keeps r s (fstCall u x z)

theorem Chain.unique {s' t} (h : Chain s t) (k : Chain s' t) : s ≈β s' := by
  induction h with
  | base e => cases k with | base d => exact e.symm.trans d
  | step _ ih => cases k with | step j => exact ih j

theorem Chain.finish {p w q} (h : Chain s p) (step : Step w p q) :
    ∃ t, Path 0 q t ∧ (w = false → q = t) ∧ Chain s t := by
  induction h generalizing q with
  | base d =>
    cases step with
    | app j i =>
      rw [still (p:=ident) trivial i.par]
      cases j with
      | app l c =>
        have same := c.par.conv.symm.trans d
        rcases opened l with rfl|⟨rfl,path⟩
        · exact ⟨_,.nil,fun _ => rfl,.base same⟩
        · exact ⟨_,joinFree ((path.app _).app _) (openG _),by simp,.step (.base same)⟩
  | step _ ih =>
    cases step with
    | app j a =>
      cases j with
      | app l b =>
        rw [tagStill l.par]
        obtain ⟨t,p,e,g⟩ := ih a
        exact ⟨_,p.arg _,fun z => congrArg (Merge.cell _) (e z),.step g⟩

theorem Keeps.finish {p w q} (h : Keeps r s p) (step : Step w p q) :
    ∃ t, Path 0 q t ∧ (w = false → q = t) ∧ Keeps r s t := by
  cases h with
  | head d ch =>
    cases step with
    | app j i =>
      rw [still (p:=ident) trivial i.par]
      cases j with
      | app j a =>
        cases j with
        | app j b =>
          cases j with
          | app l c =>
            obtain ⟨t,p,e,g⟩ := ch.finish a
            have same := c.par.conv.symm.trans d
            rcases opened l with rfl|⟨rfl,path⟩
            · exact ⟨_,(p.arg _).app _,fun z => congrArg (fstCall _ _) (e z),.head same g⟩
            · exact ⟨_,joinFree ((((path.app _).app _).app _).app _)
                (joinFree ((p.arg _).app _) (openF ..)),by simp,.head same (.step g)⟩

theorem refs {r' s' x y} (e : merge r s x ≈β merge r' s' y) : r ≈β r' ∧ s ≈β s' := by
  have complete (u v) : Completes (Keeps u v) := by
    intro a b h k
    obtain ⟨_,p,_,g⟩ := h.finish (Budget.unrestricted k)
    exact ⟨_,p,g⟩
  have kept (u v) : Kept (Keeps u v) := by
    intro a b h k
    obtain ⟨_,_,p,g⟩ := h.finish k
    exact (p rfl).symm ▸ g
  have init (u v z) : Keeps u v (merge u v z) := .head (.refl _) (.base (.refl _))
  obtain ⟨_,g,h⟩ := projectEqual (complete _ _) (complete _ _) (kept _ _) (kept _ _)
    (init r s x) (init r' s' y) e
  cases g with
  | head a l =>
    cases h with
    | head b j => exact ⟨a.symm.trans b,l.unique j⟩

theorem parameter {r' s' p q x p' q' y}
    (e : whenEqual r s p q x ≈β whenEqual r' s' p' q' y) : r ≈β r' :=
  (label 1 _ _).mp (refs (refs e).1).2

end FrontierResearch.Hierarchy.Merge
