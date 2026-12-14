import FrontierResearch.Hierarchy.PointDisappear

/-! Replay erasure with arbitrary replacements at the marked
heads, allowing dependence on local variables. -/
namespace FrontierResearch.Hierarchy.Erasure
open T Rows Trace Layer
local infixl:72 " ⬝ " => T.ap

/-- Leftmost variable, going through applications and binders.
The other subterms are unrestricted. -/
inductive Hidden : Nat → T → Prop where
  | hit {n} : Hidden n (v n)
  | app {n p q} : Hidden n p → Hidden n (p ⬝ q)
  | abs {n p} : Hidden (n+1) p → Hidden n (lam p)

inductive Patch (allowed : Nat → Prop) : Nat → T → T → Prop where
  | name {n i} : Patch allowed n (v i) (v i)
  | app {n p q r s} : Patch allowed n p q → Patch allowed n r s → Patch allowed n (p ⬝ r) (q ⬝ s)
  | abs {n p q} : Patch allowed (n+1) p q → Patch allowed n (lam p) (lam q)
  | wild {n p q i} : allowed i → Hidden (i+n) p → Patch allowed n p q

variable {allowed : Nat → Prop} {n m i : Nat} {p q r s : T}

theorem Hidden.subst (h : Hidden n p) {σ} (a : Above n m σ) :
    Hidden m (sub σ p) := by
  induction h generalizing m σ with
  | hit => rw [sub,a.atMark]; exact .hit
  | abs _ ih => exact .abs (ih a.more)
  | app _ ih => exact .app (ih a)

theorem Hidden.rename (h : Hidden n p) {f} (a : Higher n m f) :
    Hidden m (ren f p) := by
  induction h generalizing m f with
  | hit => rw [ren,a.atMark]; exact .hit
  | abs _ ih => exact .abs (ih a.more)
  | app _ ih => exact .app (ih a)

theorem Hidden.step (h : Hidden n p) (a : Par p q) : Hidden n q := by
  induction h generalizing q with
  | hit => cases a; exact .hit
  | abs _ ih => cases a with | abs a => exact .abs (ih a)
  | app _ ih =>
    cases a with
    | app f _ => exact .app (ih f)
    | beta f _ =>
      cases ih (.abs f) with
      | abs t => exact t.subst (aboveOne _ _)

theorem Hidden.outside (h : Hidden n p) (g : Scope n p) : False := by
  induction h with
  | hit => exact Nat.lt_irrefl _ g
  | abs _ ih => exact ih g
  | app _ ih => exact ih g.1

theorem Patch.rename (h : Patch allowed n p q) {f} (a : Higher n m f) :
    Patch allowed m (ren f p) (ren f q) := by
  induction h generalizing m f with
  | name => exact .name
  | abs _ ih => exact .abs (ih a.more)
  | app _ _ l r => exact .app (l a) (r a)
  | @wild n p q i u j =>
    apply Patch.wild u
    apply j.rename
    intro l
    simpa only [Nat.add_assoc] using a (l+i)

theorem Patch.subst (h : Patch allowed n p q) {σ τ : Env} (a : Above n m σ)
    (g : ∀ i, Patch allowed m (σ i) (τ i)) : Patch allowed m (sub σ p) (sub τ q) := by
  induction h generalizing m σ τ with
  | name => exact g _
  | abs _ ih =>
    apply Patch.abs
    apply ih a.more
    intro i
    cases i with
    | zero => exact .name
    | succ i => exact (g i).rename (higherSucc _)
  | app _ _ l r => exact .app (l a g) (r a g)
  | @wild n p q i u j =>
    apply Patch.wild u
    apply j.subst
    intro l
    simpa only [Nat.add_assoc] using a (l+i)

theorem Patch.beta (h : Patch allowed (n+1) p q) (j : Patch allowed n r s) :
    Patch allowed n (sub (one r) p) (sub (one s) q) := by
  apply h.subst (aboveOne _ _)
  intro i
  cases i with
  | zero => exact j
  | succ => exact .name

theorem Patch.step (h : Patch allowed n p q) (a : Par p r) : ∃ s, Par q s ∧ Patch allowed n r s := by
  induction h generalizing r with
  | name => cases a; exact ⟨_,.var _,.name⟩
  | abs _ ih =>
    cases a with
    | abs f =>
      obtain ⟨_,g,k⟩ := ih f
      exact ⟨_,.abs g,.abs k⟩
  | app hx _ l r =>
    cases a with
    | app f b =>
      obtain ⟨_,g,k⟩ := l f
      obtain ⟨_,c,d⟩ := r b
      exact ⟨_,.app g c,.app k d⟩
    | beta f b =>
      obtain ⟨_,g,k⟩ := l (.abs f)
      obtain ⟨_,c,d⟩ := r b
      cases hx with
      | abs =>
        cases g with
        | abs a =>
          cases k with
          | abs k => exact ⟨_,.beta a c,k.beta d⟩
          | wild u k =>
            cases k with
            | abs j => exact ⟨_,.app (.abs a) c,.wild u (j.subst (by
              intro z
              simp [← Nat.add_assoc,one]))⟩
      | wild u k => exact ⟨_,.app g c,.wild u ((Hidden.app k).step (.beta f b))⟩
  | wild u j => exact ⟨_,idle _,.wild u (j.step a)⟩

theorem Patch.run (h : Patch allowed n p q) (a : Run i p r) : ∃ s, Run i q s ∧ Patch allowed n r s := by
  induction a generalizing q with
  | nil => exact ⟨_,.nil,h⟩
  | step f _ ih =>
    obtain ⟨_,g,k⟩ := h.step f
    obtain ⟨_,c,d⟩ := ih k
    exact ⟨_,.step g c,d⟩

theorem Patch.clear (h : Patch allowed n p q) (g : Scope n p) : p = q := by
  induction h with
  | name => rfl
  | abs _ ih => rw [ih g]
  | app _ _ l r => rw [l g.1,r g.2]
  | @wild n p q i _ j =>
    have e := scopeRen g (r:=id) (m:=i+n) (fun i h => Nat.lt_of_lt_of_le h (Nat.le_add_left _ _))
    change Scope (i+n) (over 0 p) at e
    rw [overZero] at e
    exact (j.outside e).elim

theorem Patch.same (p n) : Patch allowed n p p := by
  induction p generalizing n with
  | v => exact .name
  | lam _ ih => exact .abs (ih _)
  | ap _ _ l r => exact .app (l _) (r _)

abbrev Fill := Patch (fun _ => True)

theorem replace (h : Within n p) (f : Patch allowed n p q) : p ≈β q := by
  obtain ⟨_,⟨_,_,_,a,b⟩,g⟩ := h
  obtain ⟨_,u,w⟩ := f.run a
  rw [← w.clear (Interpolate.runScope g b)] at u
  exact a.conv.trans u.conv.symm

theorem variants {eligible : Nat → Prop} (e : Within n p) (j : BetaEta.Eqv p q)
    (l : Patch allowed n q r) (k : Patch eligible n q s) : r ≈β s := by
  have h := (changeSyntax j n).mp e
  exact (replace h l).symm.trans (replace h k)

end FrontierResearch.Hierarchy.Erasure
