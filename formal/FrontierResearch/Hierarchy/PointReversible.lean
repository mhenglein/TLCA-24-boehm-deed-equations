import FrontierResearch.Hierarchy.PointWindow

/-! Exact quotient by reversible steps between arbitrary lambda terms.
Use the protected tape with an empty argument block. The two operations
are not assumed inverse away from the endpoints. -/
namespace FrontierResearch.Hierarchy.Reversible
open T Trace Budget Slide
local infixl:72 " ⬝ " => T.ap

def advance (a : Code) := a.left (key a)
def retreat (a : Code) := a.right (key a)

inductive Walk (a : Code) : T → T → Prop
  | same {x y} : x ≈β y → Walk a x y
  | edge {x y} : advance a x ≈β y → retreat a y ≈β x → Walk a x y
  | rev {x y} : Walk a x y → Walk a y x
  | chain {x y z} : Walk a x y → Walk a y z → Walk a x z

/-- A suffix built by backward steps from the current vertex. -/
inductive Past (a : Code) : T → T → Prop
  | endAt {x u} : x ≈β u → Past a x (rear a u)
  | step {x u z} : retreat a x ≈β u → Past a u z → Past a x (Slide.slot u z)

/-- A prefix built by forward steps up to the live front. -/
inductive Tape (a : Code) (p : T) : T → T → Prop
  | here {x z} : x ≈β p → Past a x z → Tape a p x z
  | move {x u z} : advance a u ≈β x → Tape a p u z → Tape a p x (Slide.slot u z)

inductive View (a : Code) (p : T) : T → Prop
  | mk {x z} : Tape a p x z → View a p (front a x z)

variable {a : Code} {p q x y u z b : T} {w : Bool}

theorem Tape.meet (h : Tape a p x z) (g : Past a x z) : Walk a p x := by
  induction h with
  | here e _ => exact .same e.symm
  | move e _ ih =>
    cases g with
    | step d i => exact .chain (ih i) (.edge e d)

theorem Tape.compare (h : Tape a p x z) (g : Tape a q x z) : Walk a p q := by
  induction h generalizing q with
  | here e c => exact .rev (.chain (g.meet c) (.same e))
  | move e h ih =>
    cases g with
    | here f c => exact .chain ((Tape.move e h).meet c) (.same f)
    | move _ j => exact ih j

theorem View.compare (h : View a p z) (g : View a q z) : Walk a p q := by
  cases h with
  | mk t =>
    cases g with
    | mk u => exact t.compare u

theorem Past.finish (h : Past a x z) (e : x ≈β y) (k : Step w z b) :
    ∃ t, Path 0 b t ∧ (w = false → b = t) ∧ Past a y t := by
  induction h generalizing y b with
  | endAt f =>
    cases k with
    | app g j =>
      rw [still (p:=ident) trivial j.par]
      cases g with
      | app i v =>
        rw [still (p:=ident) trivial v.par]
        cases i with
        | app t d =>
          cases t with
          | app r s =>
            rw [still ((selectors 4).nf 2 (by decide)) s.par]
            have m := e.symm.trans (f.trans d.par.conv)
            rcases opened r with rfl|⟨rfl,o⟩
            · exact ⟨_,.nil,fun _ => rfl,.endAt m⟩
            · exact ⟨_,joinFree ((((o.app _).app _).app _).app _) (openRear ..),
                by simp,.step (a.right.congr (.refl _) m) (.endAt (.refl _))⟩
  | step f _ ih =>
    cases k with
    | app i j =>
      cases i with
      | app t d =>
        rw [tagStill t.par]
        obtain ⟨_,l,c,g⟩ := ih d.par.conv j
        exact ⟨_,l.arg _,fun h => congrArg (Slide.slot _) (c h),
          .step ((a.right.congr (.refl _) e.symm).trans (f.trans d.par.conv)) g⟩

theorem Tape.finish (h : Tape a p x z) (e : x ≈β y) (k : Step w z b) :
    ∃ t, Path 0 b t ∧ (w = false → b = t) ∧ Tape a p y t := by
  induction h generalizing y b with
  | here f u =>
    obtain ⟨_,l,c,g⟩ := u.finish e k
    exact ⟨_,l,c,.here (e.symm.trans f) g⟩
  | move f _ ih =>
    cases k with
    | app i j =>
      cases i with
      | app t d =>
        rw [tagStill t.par]
        obtain ⟨_,l,c,g⟩ := ih d.par.conv j
        exact ⟨_,l.arg _,fun h => congrArg (Slide.slot _) (c h),
          .move ((a.left.congr (.refl _) d.par.conv.symm).trans (f.trans e)) g⟩

theorem View.finish (empty : a.args = []) (h : View a p z) (k : Step w z b) :
    ∃ t, Path 0 b t ∧ (w = false → b = t) ∧ View a p t := by
  cases h with
  | mk tape =>
    cases k with
    | app g j =>
      rw [still (p:=ident) trivial j.par]
      cases g with
      | app i v =>
        cases i with
        | @app _ _ _ vertex t d =>
          cases t with
          | app r s =>
            rw [still ((selectors 4).nf 1 (by decide)) s.par]
            obtain ⟨_,l,c,u⟩ := tape.finish d.par.conv v
            rcases opened r with rfl|⟨rfl,o⟩
            · exact ⟨_,(l.arg _).app _,fun e => congrArg (front _ _) (c e),.mk u⟩
            · have path := joinFree ((applyFree ((o.app _).app vertex) l).app _) (openFront ..)
              simp only [block,empty,List.map_nil,run] at path
              exact ⟨_,path,by simp,.mk (.move (.refl _) u)⟩

theorem exactKernel (empty : a.args = []) :
    startAt a p ≈β startAt a q ↔ Walk a p q := by
  constructor
  · intro e
    have complete (x) : Completes (View a x) := by
      intro u v h k
      obtain ⟨_,l,_,g⟩ := h.finish empty (Budget.unrestricted k)
      exact ⟨_,l,g⟩
    have kept (x) : Kept (View a x) := by
      intro u v h k
      obtain ⟨_,_,l,g⟩ := h.finish empty k
      exact (l rfl).symm ▸ g
    have init (x) : View a x (startAt a x) :=
      .mk (.here (.refl _) (.endAt (.refl _)))
    obtain ⟨_,h,g⟩ := projectEqual (complete _) (complete _) (kept _) (kept _) (init p) (init q) e
    exact h.compare g
  · intro w
    induction w with
    | @same x y e =>
      have r : rear a x ≈β rear a y := (((Conv.refl _).app e).app (.refl ident)).app (.refl ident)
      exact (((Conv.refl _).app e).app r).app (.refl _)
    | edge h g =>
      have j := Slide.identify (a:=a) h g
      simpa only [block,empty,List.map_nil,run] using j
    | rev _ ih => exact ih.symm
    | chain _ _ first second => exact first.trans second

def reader (a) := lam (startAt a (v 0))

theorem readerClosed (a) : Closed (reader a) := by
  have j := Commands.substituted (n:=1) (σ:=fun _ => v 0)
    (by intro i; cases i <;> exact Nat.zero_lt_succ _) (startAt a (v 0))
  rw [startAt,subRaw,key,fixed (gateData _).1] at j
  exact j

theorem readerApp (a x) : reader a ⬝ x ≈β startAt a x := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [startAt,subRaw,key,fixed (gateData _).1]
  exact .refl _

/-- The indexing type may be a vector of open terms. -/
inductive Joined {ι : Type} (P Q : ι → T) : T → T → Prop
  | same {x y : T} : x ≈β y → Joined P Q x y
  | pair (i : ι) : Joined P Q (P i) (Q i)
  | rev {x y : T} : Joined P Q x y → Joined P Q y x
  | chain {x y z : T} : Joined P Q x y → Joined P Q y z → Joined P Q x z

/-- Separate projections suffice. Only the forward move must have its
range in the second family. No common projection is required. -/
theorem endpointKernel {ι : Type} (P Q : ι → T) (empty : a.args = [])
    (forth : ∀ i, advance a (P i) ≈β Q i)
    (back : ∀ i, retreat a (Q i) ≈β P i)
    (covers : ∀ x, ∃ i, advance a x ≈β Q i) :
    reader a ⬝ p ≈β reader a ⬝ q ↔ Joined P Q p q := by
  rw [changeSides (readerApp ..) (readerApp ..), exactKernel empty]
  constructor
  · intro h
    induction h with
    | same e => exact .same e
    | @edge x y s r =>
      obtain ⟨i,v⟩ := covers x
      have u := v.symm.trans s
      have d := (back i).symm.trans ((a.right.congr (.refl _) u).trans r)
      exact .chain (.same d.symm) (.chain (.pair i) (.same u))
    | rev _ ih => exact .rev ih
    | chain _ _ i j => exact .chain i j
  · intro h
    induction h with
    | same e => exact .same e
    | pair i => exact .edge (forth i) (back i)
    | rev _ ih => exact .rev ih
    | chain _ _ i j => exact .chain i j

/-- A closed forward or backward program supplies an operation on
the current datum. The protected recursive key is unused. -/
def operation (f : T) (hf : Closed f) : OpenLaw.Op where
  run _ t := f ⬝ t
  subst := by intros; rw [sub,fixed hf]
  congr := by intro _ _ _ _ _ e; exact (Conv.refl _).app e

def program (s r : T) (hs : Closed s) (hr : Closed r) : Code :=
  ⟨operation s hs,operation r hr,[]⟩

/-- A single closed reader for all the simultaneous instances, even
when the parameters in those instances can be open or divergent. -/
theorem quotient {ι : Type} (P Q : ι → T) (s r : T) (hs : Closed s) (hr : Closed r)
    (forth : ∀ i, s ⬝ P i ≈β Q i) (back : ∀ i, r ⬝ Q i ≈β P i)
    (covers : ∀ x, ∃ i, s ⬝ x ≈β Q i) :
    ∃ A, Closed A ∧ ∀ x y, A ⬝ x ≈β A ⬝ y ↔ Joined P Q x y :=
  ⟨reader (program s r hs hr),readerClosed _,
    fun _ _ => endpointKernel (a:=program s r hs hr) P Q rfl forth back covers⟩

end FrontierResearch.Hierarchy.Reversible
