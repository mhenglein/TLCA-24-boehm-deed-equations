import FrontierResearch.Hierarchy.PointHeadSpread

/-! Every distinguished head occurs inside h I ... I, with d
copies of the identity. Add whole prefixes to make the condition
hereditary. -/
namespace FrontierResearch.Hierarchy.Saturation
open T Trace ContextTest
local infixl:72 " ⬝ " => T.ap

def copies : Nat → T → T
  | 0, t => t
  | k+1, t => copies k t ⬝ ident

inductive Full (d : Nat) : Nat → T → Prop where
  | name {n i} : i ≠ n → Full d n (v i)
  | abs {n p} : Full d (n+1) p → Full d n (lam p)
  | app {n p q} : Full d n p → Full d n q → Full d n (p ⬝ q)
  | entire {n} : Full d n (copies d (v n))

def Accept (d n : Nat) (p : T) := Full d n p ∨ ∃ k, p = copies k (v n)

variable {d n m k i : Nat} {p q a b r s : T}

theorem copyHead (k n) : AtHead n k (copies k (v n)) := by
  induction k with
  | zero => exact .start
  | succ k ih => exact ih.next _

theorem copyNormal (k n) : Normal (copies k (v n)) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨(copyHead k n).neutral,ih,trivial⟩

theorem copyRen (f k p) : ren f (copies k p) = copies k (ren f p) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [copies,ren,ih]; rfl

theorem copySub (σ k p) : sub σ (copies k p) = copies k (sub σ p) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [copies,sub,ih]; rfl

theorem Full.rename (h : Full d n p) {f : Nat → Nat}
    (e : ∀ i, i ≠ n → f i ≠ f n) : Full d (f n) (ren f p) := by
  induction h generalizing f with
  | name j => exact .name (e _ j)
  | app _ _ l r => exact .app (l e) (r e)
  | entire => rw [copyRen]; exact .entire
  | abs _ ih =>
    apply Full.abs
    apply ih (f:=up f)
    intro i g
    cases i with
    | zero => exact Nat.zero_ne_add_one _
    | succ i => exact fun j => e i (fun u => g (congrArg Nat.succ u)) (Nat.succ.inj j)

theorem Full.inst (h : Full d n p) {σ : Env}
    (e : σ n = v m) (g : ∀ i, i ≠ n → Full d m (σ i)) : Full d m (sub σ p) := by
  induction h generalizing m σ with
  | name j => exact g _ j
  | app _ _ l r => exact .app (l e g) (r e g)
  | entire => rw [copySub,sub,e]; exact .entire
  | abs _ ih =>
    apply Full.abs
    apply ih (σ:=ext σ) (by simp [ext,e])
    intro i a
    cases i with
    | zero => exact .name (Nat.zero_ne_add_one _)
    | succ i =>
      exact (g i (fun u => a (congrArg Nat.succ u))).rename (f:=Nat.succ)
        (fun _ j w => j (Nat.succ.inj w))

theorem Full.body (h : Full d n (lam p)) : Full d (n+1) p := by
  generalize e : lam p = t at h
  cases h with
  | name | app => cases e
  | abs a => cases e; exact a
  | entire => exact ((copyHead ..).neutral _ e.symm).elim

theorem Full.step (h : Full d n p) (a : Par p q) : Full d n q := by
  induction h generalizing q with
  | name j => cases a; exact .name j
  | entire => rw [still (copyNormal ..) a]; exact .entire
  | abs _ ih =>
    cases a with
    | abs b => exact .abs (ih b)
  | app _ _ l r =>
    cases a with
    | app u w => exact .app (l u) (r w)
    | beta u w =>
      apply (l (.abs u)).body.inst (by rfl)
      intro i g
      cases i with
      | zero => exact r w
      | succ => exact .name (fun j => g (congrArg Nat.succ j))

theorem Accept.parts (h : Accept d n (p ⬝ q)) : Accept d n p ∧ Accept d n q := by
  have split (k) (e : p ⬝ q = copies k (v n)) : Accept d n p ∧ Accept d n q := by
    cases k with
    | zero => cases e
    | succ k =>
      simp only [copies,T.ap.injEq] at e
      exact ⟨.inr ⟨_,e.1⟩,e.2.symm ▸ Or.inl (.abs (.name (Nat.zero_ne_add_one _)))⟩
  rcases h with a | ⟨k,e⟩
  · generalize e : p ⬝ q = t at a
    cases a with
    | name | abs => cases e
    | app l r => cases e; exact ⟨.inl l,.inl r⟩
    | entire => exact split _ e
  · exact split k e

theorem Accept.body (h : Accept d n (lam p)) : Full d (n+1) p := by
  rcases h with a | ⟨k,e⟩
  · exact a.body
  · exact ((copyHead ..).neutral _ e.symm).elim

def region (d : Nat) : Region where
  ok := Accept d
  args h := Accept.parts h
  body h := .inl (Accept.body h)
  stable := by
    rintro n p q (a|⟨k,rfl⟩) j
    · exact .inl (a.step j)
    · exact .inr ⟨k,still (copyNormal ..) j⟩

end FrontierResearch.Hierarchy.Saturation
