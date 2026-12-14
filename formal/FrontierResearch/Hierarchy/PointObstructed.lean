import FrontierResearch.Hierarchy.PointAtDepth

/-! A high variable filled with a rigid application whose last
argument is normal and fails the full packet test must disappear
whenever the instance reaches the region. -/
namespace FrontierResearch.Hierarchy.Saturation
open T Trace Rows ContextTest Seeds Erasure
local infixl:72 " ⬝ " => T.ap

def Obstructed (d n : Nat) (t : T) :=
  ∃ p q, Rigid p ∧ Normal q ∧ ¬Full d n q ∧ t = p ⬝ q

def Beyond (k d n : Nat) (σ : Env) := ∀ i, k ≤ i → Obstructed d n (σ i)

variable {d n m k i : Nat} {p q a b r s t : T} {σ : Env}

theorem fullIdent (d n) : Full d n ident := .abs (.name (Nat.zero_ne_add_one _))

theorem Full.lower (h : Full d (n+1) (wk p)) : Full d n p := by
  rw [← dropWk ident p]
  apply h.inst (by rfl)
  intro i e
  cases i with
  | zero => exact fullIdent ..
  | succ i => exact .name (fun j => e (congrArg Nat.succ j))

theorem Accept.last (g : Accept d n (p ⬝ q)) : Full d n q := by
  have u (k) (e : p ⬝ q = copies k (v n)) : Full d n q := by
    cases k with
    | zero => cases e
    | succ k => cases e; exact fullIdent ..
  rcases g with a | ⟨k,e⟩
  · generalize e : p ⬝ q = t at a
    cases a with
    | name | abs => cases e
    | app _ b => cases e; exact b
    | entire => exact u _ e
  · exact u _ e

theorem Obstructed.step (h : Obstructed d n p) (e : Par p q) : Obstructed d n q := by
  obtain ⟨r,s,g,j,k,rfl⟩ := h
  cases e with
  | app a b =>
    rw [still j b]
    exact ⟨_,_,fun u f => g u (a.conv.trans f),j,k,rfl⟩
  | beta => exact (g _ (.refl _)).elim

theorem Obstructed.excludes (h : Obstructed d n p) (e : Run m p q) : ¬Accept d n q := by
  have j : Obstructed d n q := by
    induction e with
    | nil => exact h
    | step a _ ih => exact ih (h.step a)
  obtain ⟨_,_,_,_,a,rfl⟩ := j
  exact fun g => a g.last

theorem Beyond.more (h : Beyond k d n σ) : Beyond (k+1) d (n+1) (ext σ) := by
  intro i g
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨r,s,a,b,c,e⟩ := h i (Nat.le_of_succ_le_succ g)
    exact ⟨_,_,Windowed.wkHard a,renNormal b Nat.succ,fun x => c x.lower,
      congrArg (ren Nat.succ) e⟩

theorem limit (a : Fill σ p q) (h : Beyond k d n σ) (e : Accept d n q) : Scope k p := by
  induction a generalizing n k with
  | slot b => exact Nat.lt_of_not_ge (fun w => (h _ w).excludes b e)
  | app _ _ l r => exact ⟨l h e.parts.1,r h e.parts.2⟩
  | abs _ ih => exact ih h.more (.inl e.body)

theorem erase (u : Hard σ) (h : Beyond k d n σ)
    (e : Fills d n (sub σ p)) : Within k p := by
  obtain ⟨_,⟨_,_,_,a,b⟩,g⟩ := e
  obtain ⟨_,j,w⟩ := Seeds.liftRun u a
  have f : (region d).ok n _ := .inl g
  exact ⟨_,j.conv,limit w h (Region.run f b)⟩

end FrontierResearch.Hierarchy.Saturation
