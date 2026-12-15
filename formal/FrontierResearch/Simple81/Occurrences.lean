import FrontierResearch.Simple81.Copies

/-! Count maximal applications headed by a given free name, including
ones below binders. For the copied term also inspect the first operand. -/
namespace FrontierResearch.Simple81.Length
open T
local infixl:72 " ⬝ " => T.ap

/-- k arguments already collected from the operator path. -/
def has : T → Nat → Nat → Nat → Prop
  | v j,i,d,k => j = i ∧ k = d
  | lam p,i,d,_ => has p (i+1) d 0
  | ap f t,i,d,k => has f i d (k+1) ∨ has t i d 0

def atLength (i d) (p : T) := has p i d 0

/-- The same traversal with an extra test G on the first argument.
A vacant argument position is initialized with I. -/
def find (G : T → Prop) : T → Nat → Nat → Nat → T → Prop
  | v j,i,d,k,t => j = i ∧ k = d ∧ G t
  | lam p,i,d,_,_ => find G p (i+1) d 0 ident
  | ap f t,i,d,k,_ => find G f i d (k+1) t ∨ find G t i d 0 ident

def withFirst (i d) (t p : T) := find (fun b => b ≈β t) p i d 0 ident

variable {p q t b : T} {n i a z d k : Nat}

theorem noHas (c : Scope n p) (e : n ≤ i) : ¬has p i d k := by
  induction p generalizing i n k with
  | v j => simp only [has]; change j < n at c; omega
  | lam p ih => exact ih c (Nat.succ_le_succ e)
  | ap f t l r => exact fun h => h.elim (l c.1 e) (r c.2 e)

theorem noFind {G : T → Prop} (c : Scope n p) (e : n ≤ i) : ¬find G p i d k t := by
  induction p generalizing i n k t with
  | v j => simp only [find]; change j < n at c; omega
  | lam p ih => exact ih c (Nat.succ_le_succ e)
  | ap f t l r => exact fun h => h.elim (l c.1 e) (r c.2 e)

theorem Copy.lengthZero (h : Copy a z t n p q) (k) :
    has p (a+n) 0 k ↔ has q n 0 k := by
  induction h generalizing k with
  | bound e => simp only [has]; omega
  | bare => simp [has]
  | packet u c _ =>
    rw [has,has,has,or_iff_left (noHas c (Nat.zero_le _))]
    omega
  | ground u _ g =>
    exact ⟨fun e => (u (Nat.add_right_cancel e.1)).elim,
      fun e => (noHas g.closed (Nat.zero_le _) e).elim⟩
  | abs _ ih => exact ih 0
  | app _ _ l r => exact or_congr (l _) (r 0)

theorem Copy.grow (h : Copy a z t n p q) {w} (j : has p (z+n) d k) :
    find (fun b => b ≈β t) q n (d+1) k w := by
  induction h generalizing k w with
  | bound e => simp only [has] at j; omega
  | bare e => simp only [has] at j; omega
  | packet _ _ g => exact .inl ⟨rfl,congrArg Nat.succ j.2,g⟩
  | ground _ e _ => simp only [has] at j; omega
  | abs _ ih => exact ih j
  | app _ _ l r => exact j.imp (fun u => l u) (fun u => r u)

theorem Copy.origin (h : Copy a z t n p q) (ne : ¬t ≈β b) {w}
    (j : find (fun u => u ≈β b) q n d k w) : has p (a+n) d k := by
  induction h generalizing k w with
  | bound e => simp only [find] at j; omega
  | bare => exact ⟨rfl,j.2.1⟩
  | packet _ c g =>
    rcases j with j|j
    · exact (ne (g.symm.trans j.2.2)).elim
    · exact (noFind c (Nat.zero_le _) j).elim
  | ground _ _ g => exact (noFind g.closed (Nat.zero_le _) j).elim
  | abs _ ih => exact ih j
  | app _ _ l r => exact j.imp (fun u => l u) (fun u => r u)

/-- Changing a direct value b to λx.b x cannot be observed when
every use is supplied at least one argument. -/
theorem adjust {σ τ : Env} (same : ∀ j, j ≠ i → σ j = τ j)
    (applied : ∀ ρ x, ren ρ (σ i) ⬝ x ≈β ren ρ (τ i) ⬝ x) (h : ¬has p i 0 k) :
    (k = 0 → sub σ p ≈β sub τ p) ∧ (∀ t, sub σ p ⬝ t ≈β sub τ p ⬝ t) := by
  have both {x y} (e : x ≈β y) {k : Nat} : (k = 0 → x ≈β y) ∧ (∀ t, x ⬝ t ≈β y ⬝ t) :=
    ⟨fun _ => e,fun _ => e.app (.refl _)⟩
  induction p generalizing σ τ i k with
  | v j =>
    by_cases e : j = i
    · subst j
      refine ⟨fun u => (h ⟨rfl,u⟩).elim,?_⟩
      intro t
      have w := applied id t
      simpa only [asRen,id,subId,sub] using w
    · rw [sub,sub,same _ e]; exact both (.refl _)
  | lam p ih =>
    have x : ∀ j, j ≠ i+1 → ext σ j = ext τ j := by
      intro j e
      cases j with
      | zero => rfl
      | succ j => rw [ext,ext,same _ (by omega)]
    have y : ∀ ρ t, ren ρ (ext σ (i+1)) ⬝ t ≈β ren ρ (ext τ (i+1)) ⬝ t := by
      intro ρ t
      rw [ext,ext,renRen,renRen]
      exact applied _ _
    exact both ((ih x y h).1 rfl).abs
  | ap f t l r =>
    have a := (l same applied (fun u => h (.inl u))).2 (sub σ t)
    have b := (r same applied (fun u => h (.inr u))).1 rfl
    exact both (a.trans ((Conv.refl _).app b))

end FrontierResearch.Simple81.Length
