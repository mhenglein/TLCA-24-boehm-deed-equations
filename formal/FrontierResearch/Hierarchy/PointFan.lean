import FrontierResearch.Hierarchy.PointUbiquity
import FrontierResearch.Sharp

/-! The open substitution sending each name to b πᵢ preserves
inequalities and reflects persistence of closed frozen terms. -/
namespace FrontierResearch.Hierarchy.Permanent
open T Rows Plotkin Trace Interpolate
local infixl:72 " ⬝ " => T.ap

def Fan (n : Nat) (σ : Env) := ∀ i, σ i = v i ∨ ∃ p, σ i = v n ⬝ p ∧ Normal p
def fan (m : Nat) : Env := fun i => v 0 ⬝ markers m i

variable {n m i : Nat} {p q t : T} {σ : Env}

theorem fanOk (m) : Fan 0 (fan m) := by
  intro i
  refine .inr ⟨markers m i,rfl,?_⟩
  unfold markers
  induction m <;> simp_all

theorem Fan.neutral (h : Fan n σ) (i) : Neutral (σ i) := by
  rcases h i with e | ⟨_,e,f⟩ <;> simp [Neutral,Head, *]

theorem Fan.lift (h : Fan n σ) : Fan (n+1) (ext σ) := by
  intro i
  cases i with
  | zero => exact .inl rfl
  | succ i =>
    rcases h i with e | ⟨_,e,f⟩
    · exact .inl (by simp [ext,e])
    · exact .inr ⟨_,by rw [ext,e]; rfl,renNormal f _⟩

theorem Fan.fixes (h : Fan n σ) (a : Scope n (sub σ p)) : sub σ p = p := by
  induction p generalizing n σ with
  | v i =>
    rcases h i with e | ⟨_,e,_⟩
    · exact e
    · rw [sub,e] at a
      exact (Nat.lt_irrefl _ a.1).elim
  | lam _ ih => exact congrArg lam (ih h.lift a)
  | ap _ _ l r => rw [sub,l h a.1,r h a.2]

theorem Fan.reflect (h : Fan n σ) (c : Closed t) (bad : ¬ Normal t) (a : Has t (sub σ p)) : Has t p := by
  induction p generalizing n σ with
  | v i => exact (bad (a.normal (h.neutral i).2)).elim
  | lam p ih =>
    simp only [sub] at a
    cases a with
    | here => rw [show lam _ = lam p from h.fixes (p:=lam p) (bigger c _)]; exact .here
    | under b => exact .under (ih h.lift b)
  | ap p q l r =>
    simp only [sub] at a
    cases a with
    | here => rw [show _ ⬝ _ = p ⬝ q from h.fixes (p:=p ⬝ q) (bigger c _)]; exact .here
    | left b => exact .left (l h b)
    | right b => exact .right (r h b)

theorem Fan.peel {p u s k} (hs : Fan k s) (h : Par (sub s p) u) :
    ∃ t, Par p t ∧ sub s t = u := by
  induction p generalizing k s u with
  | v i => exact ⟨_,.var i,still (hs.neutral i).2 h |>.symm⟩
  | lam b ih =>
    cases h with
    | abs a =>
      obtain ⟨_,j,rfl⟩ := ih hs.lift a
      exact ⟨_,.abs j,rfl⟩
  | ap f a ih ia =>
    simp only [sub] at h
    generalize e : sub s f = g at h
    cases h with
    | app j l =>
      rw [← e] at j
      obtain ⟨_,b,rfl⟩ := ih hs j
      obtain ⟨_,c,rfl⟩ := ia hs l
      exact ⟨_,.app b c,rfl⟩
    | beta j l =>
      cases f with
      | v i => exact ((hs.neutral i).1 _ e).elim
      | ap => contradiction
      | lam b =>
        obtain ⟨_,c,rfl⟩ := ia hs l
        have eq := lam.inj e
        rw [← eq] at j
        obtain ⟨_,d,E⟩ := ih hs (.abs j)
        cases d with
        | abs g =>
          rw [← lam.inj E]
          exact ⟨_,.beta g c,(betaSub _ _ _).symm⟩

theorem Fan.path {p u s k n} (hs : Fan k s) (h : Run n (sub s p) u) :
    ∃ t, Run n p t ∧ sub s t = u := by
  induction n generalizing p with
  | zero => cases h; exact ⟨_,.nil,rfl⟩
  | succ n ih =>
    cases h with
    | step a b =>
      obtain ⟨_,c,rfl⟩ := hs.peel a
      obtain ⟨_,d,e⟩ := ih b
      exact ⟨_,.step c d,e⟩

theorem Fan.recovers (h : Fan n σ) (f : Frozen t) (j : Persistent t (sub σ p)) :
    Persistent t p := by
  obtain ⟨_,_,a,b⟩ := j
  obtain ⟨_,l,rfl⟩ := h.path a
  exact ⟨_,_,l,fun k => h.reflect f.closed f.abnormal (b (k.inst _))⟩

theorem unFan (h : Scope m p) : sub (fun _ => table m v) (sub (fan m) p) ≈β p := by
  rw [subSub]
  apply Conv.trans (q:=sub v p) _ (by rw [subId]; exact .refl _)
  apply subCongr h
  intro i hi
  rw [fan,sub,sub,fixed (selectorClosed hi)]
  exact dispatch m v i hi

theorem fanReflect (a : Scope m p) (b : Scope m q) (e : sub (fan m) p ≈β sub (fan m) q) :
    p ≈β q := (unFan a).symm.trans ((e.inst _).trans (unFan b))

end FrontierResearch.Hierarchy.Permanent
