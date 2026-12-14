import FrontierResearch.Hierarchy.PointColors
import FrontierResearch.Reuse.Rigidity

/-! Duplicate an arbitrary open term, giving each copy a private
argument. Without erasure, all its other arguments can be separated
in every true context comparison, subject to a test on expansions. -/
namespace FrontierResearch.Hierarchy.Seeds
open T Trace Rows Universal Observe Plotkin

def fresh (i : Nat) : Nat → Nat
  | 0 => i+i
  | j+1 => j+j+1

def copies (p : T) : Env := fun i => ren (fresh i) p
def instances (p : T) (w : Nat → Env) : Env := fun i => sub (w i) p
def Erases (p) := ∀ l r : Env, (∀ i, l (i+1) = r (i+1)) → sub l p ≈β sub r p

variable {p q l r : T} {i j : Nat}

theorem uniqueColor (e : Essential (i+i) (copies p j)) : j = i := by
  obtain ⟨k,_,a⟩ := occPre (r:=fresh j) (t:=p) (e .nil)
  cases k <;> simp only [fresh] at a <;> omega

theorem copiesIndependent (h : Rigid p) (e : Essential 0 p) (w) :
    Transfer (copies p) (instances p w) := by
  have b : Hard (copies p) := fun i => hardRen h _
  let d : Nat → Env := fun i k => if k = i+i then w i 0 else w i (k / 2 + 1)
  have eq : instances p w = fun i => sub (d i) (copies p i) := by
    funext i
    rw [copies,subRen]
    unfold instances
    congr 1
    funext k
    cases k with
    | zero => simp only [fresh,d,if_true]
    | succ k =>
      simp only [fresh,d,if_neg (show k+k+1 ≠ i+i by omega)]
      exact congrArg (w i) (by omega)
  rw [eq]
  apply independent b
  intro i j a
  exact uniqueColor (a _ (e.renaming (fresh j)))

theorem noUse (e : ¬ Essential 0 p) : Erases p := by
  intro l r g
  apply essentialSub
  intro x h
  cases x with
  | zero => exact (e h).elim
  | succ i => rw [g]; exact .refl _

def Expanded (mask : Nat → Bool) (p : T) (w : Nat → Env) : Env :=
  fun i => if mask i then eta (instances p w i) else instances p w i

/-- Both assumptions compare the same two arbitrary contexts. They
differ in how the copies of the given term fill the slots. -/
theorem dichotomy (mask)
    (a : sub (copies p) l ≈β sub (copies p) r)
    (d : ∀ w, sub (Expanded mask p w) l ≈β sub (Expanded mask p w) r) :
    Erases p ∨ ∀ w, sub (instances p w) l ≈β sub (instances p w) r := by
  by_cases e : Essential 0 p
  · right
    intro w
    by_cases h : Rigid p
    · exact copiesIndependent h e w l r a
    unfold Rigid at h
    obtain ⟨t,f⟩ := Classical.not_forall.mp h
    have u : p ≈β lam t := Classical.byContradiction f
    have eq (i) : instances p w i ≈β Expanded mask p w i := by
      unfold Expanded
      split
      · exact Reuse.expand (u.inst (w i))
      · exact .refl _
    exact (restricted (fun i _ => eq i)).trans
      ((d w).trans (restricted (fun i _ => (eq i).symm)))
  · exact .inl (noUse e)

end FrontierResearch.Hierarchy.Seeds
