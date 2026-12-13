import FrontierResearch.Machine
/-!
The finite table and the uniform embedding both use numbers for beta
classes in their proofs. The generated programs never compute these numbers.
No decidability of conversion is assumed or obtained.
-/
namespace FrontierResearch.Diagram
open T Plotkin Observe Machine
local infixl:72 " ⬝ " => T.ap

def index (x y : Nat) := (x+y)*(x+y)+x

theorem smaller {x y u w} (h : x+y < u+w) : index x y < index u w := by
  have a := Nat.mul_le_mul (show x+y+1 ≤ u+w from h) (show x+y+1 ≤ u+w from h)
  rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at a
  unfold index
  omega

theorem indexInj {x y u w} (e : index x y = index u w) : x = u ∧ y = w := by
  have a : ¬ x+y < u+w := fun h => (Nat.ne_of_lt (smaller h)) e
  have b : ¬ u+w < x+y := fun h => (Nat.ne_of_lt (smaller h)) e.symm
  unfold index at e
  rw [show x+y = u+w by omega] at e
  omega

def number : T → Nat
  | v i => 3*i
  | lam p => 3*number p+1
  | ap f a => 3*index (number f) (number a)+2

theorem numberInj {p q} (e : number p = number q) : p = q := by
  induction p generalizing q with
  | v i => cases q <;> simp only [number] at e <;> first | omega | exact congrArg v (by omega)
  | lam p ih =>
    cases q with
    | lam q => simp only [number] at e; exact congrArg lam (ih (by omega))
    | _ => simp only [number] at e; omega
  | ap f a u w =>
    cases q with
    | ap g b =>
      simp only [number] at e
      have l := indexInj (show index (number f) (number a) = index (number g) (number b) by omega)
      rw [u l.1,w l.2]
    | _ => simp only [number] at e; omega

noncomputable def reprOf (x : T) := Classical.choose (show ∃ y, x ≈β y from ⟨x,.refl _⟩)
noncomputable def name (x : T) := number (reprOf x)

theorem reprEq (x : T) : x ≈β reprOf x :=
  Classical.choose_spec (show ∃ y, x ≈β y from ⟨x,.refl _⟩)

theorem names {x y} : name x = name y ↔ x ≈β y := by
  constructor
  · intro h
    have e : reprOf x = reprOf y := numberInj h
    exact (reprEq x).trans (e.symm ▸ (reprEq y).symm)
  · intro h
    have j : Conv x = Conv y := by
      funext t
      exact propext ⟨fun a => h.symm.trans a,fun a => h.trans a⟩
    have a : reprOf x = reprOf y := by unfold reprOf; congr
    exact congrArg number a

noncomputable def val (i : Nat) : T := by
  classical
  exact if h : ∃ x, name x = i then Classical.choose h else ident

theorem value (x) : val (name x) ≈β x := by
  have h : ∃ y, name y = name x := ⟨x,rfl⟩
  unfold val
  rw [dif_pos h]
  exact names.mp (Classical.choose_spec h)

noncomputable def transition (i : Nat) (t : T) := name (val i ⬝ sub val t)

theorem original (n) : Implements n transition val :=
  fun i _ t _ _ _ => (value (val i ⬝ sub val t)).symm

/-- Given an assignment, replace each value by its representative state. -/
noncomputable def assign (s a : Env) : Env := fun i => s (name (a i))

theorem widen {m n t} (h : Scope m t) (e : m ≤ n) : Scope n t := by
  have j := scopeRen (m:=n) (r:=id) h (fun _ u => Nat.lt_of_lt_of_le u e)
  rwa [renSame (r:=id) (by intros; rfl)] at j

theorem finiteScope (t : T) : ∃ m, Scope m t := by
  induction t with
  | v i => exact ⟨i+1,Nat.lt_succ_self _⟩
  | lam p ih =>
    obtain ⟨m,e⟩ := ih
    exact ⟨m,widen (n:=m+1) e (Nat.le_succ _)⟩
  | ap f x a b =>
    obtain ⟨m,u⟩ := a
    obtain ⟨n,w⟩ := b
    exact ⟨m+n,widen u (by omega),widen w (by omega)⟩

theorem agrees (a : Env) (t : T) : sub (assign val a) t ≈β sub a t := by
  obtain ⟨m,h⟩ := finiteScope t
  exact subCongr h (fun _ _ => value _)

end FrontierResearch.Diagram
