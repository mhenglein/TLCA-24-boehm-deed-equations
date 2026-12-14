import FrontierResearch.Hierarchy.PointCopies
import FrontierResearch.Hierarchy.PointListening

/-! Three open equations with a shared parameter in distinct calls.
A negative instance of the independent equation forces erasure. -/
namespace FrontierResearch.Hierarchy.Sharing
open T Trace Rows Plotkin Seeds
local infixl:72 " ⬝ " => T.ap

def test (a t) := a ⬝ t ⬝ ident ≈β a ⬝ t ⬝ lam ident
def child (a y z) := a ⬝ lam (wk y) ⬝ z

def Diagonal (a) := ∀ y, test a (a ⬝ y ⬝ y)
def Shared (a) := ∀ y z w, test a (a ⬝ child a y z ⬝ child a y w)
def ExpandedFirst (a) := ∀ x y z w, test a (a ⬝ eta (child a x z) ⬝ child a y w)
def Separate (a) := ∀ x y z w, test a (a ⬝ child a x z ⬝ child a y w)
def Erasing (a) := ∀ y z w, child a y z ≈β child a y w

variable {a : T}

theorem arity (c : Closed a) (h : Diagonal a) : ∃ b, a ⬝ v 0 ≈β lam b := by
  apply Classical.byContradiction
  intro no
  have r : Rigid (a ⬝ v 0) := fun b e => no ⟨b,e⟩
  have j : Rigid (a ⬝ (a ⬝ v 0 ⬝ v 0)) := by
    have d := Rotation.rigidAfter (σ:=one (a ⬝ v 0 ⬝ v 0)) r (by
      intro i
      cases i with
      | zero => exact rigidApp r _
      | succ => exact rigidVar _)
    rwa [sub,fixed c] at d
  exact Rotation.apartIL (cancel j j (h _)).2

def query (a t) := a ⬝ (a ⬝ v 0 ⬝ v 1) ⬝ t
def packet (a) := child a (v 1) (v 0)
def mask (i : Nat) := decide (i = 0)

theorem subPacket (c : Closed a) (σ) : sub σ (packet a) = child a (σ 1) (σ 0) := by
  simp only [packet,child,sub,fixed c,throughWk]

theorem queryIff (c : Closed a) (σ) :
    sub σ (query a ident) ≈β sub σ (query a (lam ident)) ↔ test a (a ⬝ σ 0 ⬝ σ 1) := by
  simp only [query,test,sub,fixed c]
  rfl

theorem alternative (c : Closed a) (h : Shared a) (e : ExpandedFirst a) :
    Erasing a ∨ Separate a := by
  have s : sub (copies (packet a)) (query a ident) ≈β
      sub (copies (packet a)) (query a (lam ident)) := by
    rw [queryIff c]
    simp only [copies,packet,child,wk,ren,fixedRen c,up]
    exact h (v 1) (v 0) (v 2)
  have t (w) : sub (Expanded mask (packet a) w) (query a ident) ≈β
      sub (Expanded mask (packet a) w) (query a (lam ident)) := by
    rw [queryIff c]
    simp only [Expanded,mask,decide_true,if_true,show (1:Nat) ≠ 0 by decide,
      decide_false,Bool.false_eq_true,if_false,instances,subPacket c]
    exact e _ _ _ _
  rcases Seeds.dichotomy mask s t with z|z
  · left
    intro y p q
    have d := z (push p (one y)) (push q (one y)) (fun _ => rfl)
    rw [subPacket c,subPacket c] at d
    exact d
  · right
    intro x y p q
    have d := z (fun i => if i = 0 then push p (one x) else push q (one y))
    rw [queryIff c] at d
    simp only [instances,subPacket c,if_true,if_neg (show (1:Nat) ≠ 0 by decide)] at d
    exact d

theorem eraseSuffices (h : Diagonal a) (e : Erasing a) : Shared a := by
  intro y z w
  have k := (Conv.refl a).app ((Conv.refl (a ⬝ child a y z)).app (e y z w).symm)
  exact ((k.app (.refl _)).trans (h _)).trans (k.symm.app (.refl _))

theorem classify (c : Closed a) (d : Diagonal a) (e : ExpandedFirst a) :
    Shared a ↔ Erasing a ∨ Separate a :=
  ⟨fun s => alternative c s e,Or.rec (eraseSuffices d) (fun h y => h y y)⟩

end FrontierResearch.Hierarchy.Sharing
