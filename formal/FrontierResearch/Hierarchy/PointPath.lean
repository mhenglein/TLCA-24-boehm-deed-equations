import FrontierResearch.Hierarchy.PointMoves

/-! Soundness requirements on the variable programs. A complete
front transition consumes the block it just generated. A rear
transition is allowed to lengthen its record. -/
namespace FrontierResearch.Hierarchy.Slide
open T Trace Budget
open OpenLaw (Ctx enter Le)
local infixl:72 " ⬝ " => T.ap

def Gives (m : Model) (e : Ctx) (d : Nat) (p x : T) :=
  ∃ y, Read m e d (some false) p y [] ∧ y ≈β x

inductive Payable (m : Model) (e : Ctx) (d : Nat) : Stack → Stack → Prop
  | nil : Payable m e d [] []
  | cons {p x l r} : Gives m e d p x → Payable m e d l r → Payable m e d (p::l) (x::r)

structure Valid (m : Model) : Prop where
  front : ∀ {e d p x}, Read m e d (some false) p x [] →
    Gives m e d (m.code.left (key m.code) p) (m.sem.left d x)
  rear : ∀ {e d p x}, Read m e d (some false) p x [] →
    Gives m e d (m.code.right (key m.code) p) (m.sem.right d x)
  args : ∀ e d, Payable m e d (block m.code (key m.code)) (m.sem.suffix d)

def Back (m : Model) (e : Ctx) (d : Nat) (i : Option Bool) (w : Bool) (p x : T) (l : Stack) :=
  match i with
  | some k => ∃ t y, Path 0 p t ∧ (w = false → p = t) ∧ Read m e d (some k) t y l ∧ x ≈β y
  | none => ∃ t y r, Path 0 p t ∧ (w = false → p = t) ∧ Read m e d none t y r ∧ Longer m.sem d l x r y

variable {m : Model} {d : Nat} {e : Ctx} {k j w : Bool} {p q t x y z u : T} {l r a s : Stack}

theorem Payable.use (g : Payable m e d l s)
    (h : Read m e d (some true) p x (s ++ a)) :
    Read m e d (some k) (run p l) x a := by
  induction g generalizing p with
  | nil => exact h.mono (fun _ => id) (show Le k true from fun _ => rfl)
  | cons g _ ih =>
    obtain ⟨_,j,v⟩ := g
    exact ih (.pay h j v)

theorem Valid.push (g : Valid m) (h : Read m e d (some false) p x [])
    (b : Read m e d none z y l) (u : Cut m.sem d x l y a t) :
    Read m e d (some k)
      (run (Slide.front m.code (m.code.left (key m.code) p) (slot p z)) (block m.code (key m.code)))
      (Layer.over d m.sem.y ⬝ t) a := by
  obtain ⟨_,j,v⟩ := g.front h
  exact (g.args e d).use (.front j (.slot h b) (.before v u))

theorem backBeta (h : Le k j) (l : Back m e d (some j) w (lam p) x [])
    (r : Back m e d (some (!j)) w q y []) :
    Back m e d (some k) w (sub (one q) p) (x ⬝ y) [] := by
  obtain ⟨_,_,f,i,a,u⟩ := l
  obtain ⟨_,_,g,b,z,t⟩ := r
  obtain ⟨_,rfl,c⟩ := OpenLaw.inside f
  cases a with
  | abs v =>
    refine ⟨_,_,OpenLaw.contract c g,?_,v.beta z h,(u.app t).trans (Par.beta (idle _) (idle _)).conv⟩
    intro w
    rw [lam.inj (i w),b w]

theorem backFront (g : Valid m) (c : Cut m.sem d x l y a t)
    (h : Step w (start (source m.code)) u)
    (b : Back m e d (some false) w p x []) (j : Back m e d none w z y l) :
    Back m e d (some k) w (u ⬝ markers 4 1 ⬝ p ⬝ z ⬝ ident) (Layer.over d m.sem.y ⬝ t) a := by
  obtain ⟨_,_,f,i,r,v⟩ := b
  obtain ⟨_,_,_,l,e,b,w'⟩ := j
  have u := c.longer v w'
  rcases opened h with rfl|⟨rfl,o⟩
  · refine ⟨_,_,(applyFree (f.arg _) l).app _,?_,.front r b u,.refl _⟩
    intro h
    rw [i h,e h]
  · exact ⟨_,_,joinFree ((applyFree (applyFree (o.app _) f) l).app _)
      (openFront ..),by simp,g.push r b u,.refl _⟩

theorem backRear (g : Valid m) (h : Step w (start (source m.code)) u)
    (b : Back m e d (some false) w p x []) :
    Back m e d none w (u ⬝ markers 4 2 ⬝ p ⬝ ident ⬝ ident) x [] := by
  obtain ⟨_,_,f,i,r,v⟩ := b
  rcases opened h with rfl|⟨rfl,o⟩
  · exact ⟨_,_,_,((f.arg _).app _).app _,fun t => congrArg (rear m.code) (i t),
      .rear r,.same .nil v⟩
  · obtain ⟨y,b,j⟩ := g.rear r
    have p : m.sem.right d x ≈β y := (m.sem.right.congr v).trans j.symm
    exact ⟨_,_,_,joinFree (((applyFree (o.app _) f).app _).app _) (openRear ..),
      by simp,.slot b (.rear b),[y],.refl _,.next p (.stop (.refl _))⟩

end FrontierResearch.Hierarchy.Slide
