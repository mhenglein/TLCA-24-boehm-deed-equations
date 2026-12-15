import FrontierResearch.Hierarchy.PointLift
import FrontierResearch.Simple81.Table

/-! C201. Relate an open term to either of its two instances.
We track the origin of every occurrence of u. For a direct site we
only need the weaker invariant that it is closed, rigid or one
expansion of a rigid term. A crossing step can drop this expansion. -/
namespace FrontierResearch.Simple81.Length
open T Rows Plotkin Hierarchy.Layer Hierarchy.Interpolate
local infixl:72 " ⬝ " => T.ap

inductive Ground : T → Prop
  | hard {t} : Closed t → Rigid t → Ground t
  | soft {t} : Closed t → Rigid t → Ground (lam (t ⬝ v 0))

variable {t p q r s : T} {a z n m : Nat}

theorem Ground.closed (h : Ground t) : Closed t := by
  cases h with
  | hard c _ => exact c
  | soft c _ => exact ⟨bigger c 1,Nat.zero_lt_succ _⟩

theorem Ground.direct (c : Closed t) (h : Rigid t) {i} (e : i ≤ 1) :
    Ground (expand i t) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact .hard c h
  · simp only [expand,Trace.wk,fixedRen c]
    exact .soft c h

theorem Ground.step (h : Ground t) (e : Par t p) : Ground p := by
  cases h with
  | hard c j => exact .hard (parScope c e) (fun _ u => j _ (e.conv.trans u))
  | soft c j =>
    cases e with
    | abs e =>
      cases e with
      | app g k =>
        cases k
        exact .soft (parScope c g) (fun _ u => j _ (g.conv.trans u))
      | beta => exact (j _ (.refl _)).elim

/-- a is the direct source of u and z the source of u t.
n counts surrounding binders in the term being compared. -/
inductive Copy (a z : Nat) (t : T) : Nat → T → T → Prop
  | bound {i n : Nat} : i < n → Copy a z t n (v i) (v i)
  | bare {n : Nat} : a ≠ z → Copy a z t n (v (a+n)) (v n)
  | packet {n : Nat} {b : T} : a ≠ z → Closed b → b ≈β t → Copy a z t n (v (z+n)) (v n ⬝ b)
  | ground {i n : Nat} {b : T} : i ≠ a → i ≠ z → Ground b → Copy a z t n (v (i+n)) b
  | abs {n : Nat} {p q : T} : Copy a z t (n+1) p q → Copy a z t n (lam p) (lam q)
  | app {n : Nat} {p q r s : T} : Copy a z t n p q → Copy a z t n r s →
      Copy a z t n (p ⬝ r) (q ⬝ s)

theorem Copy.rename (h : Copy a z t n p q) {f}
    (e : Higher n m f) (j : ∀ i, i < n → f i < m) :
    Copy a z t m (ren f p) (ren f q) := by
  induction h generalizing m f with
  | bound k => exact .bound (j _ k)
  | bare u => rw [ren,ren,e _,e.atMark]; exact .bare u
  | packet u c k =>
    rw [ren,ren,ren,e _,e.atMark,fixedRen c]
    exact .packet u c k
  | ground u w g =>
    rw [ren,e _,fixedRen g.closed]
    exact .ground u w g
  | abs _ ih =>
    apply Copy.abs
    apply ih e.more
    intro i k; cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ => exact Nat.succ_lt_succ (j _ (Nat.lt_of_succ_lt_succ k))
  | app _ _ l r => exact .app (l e j) (r e j)

theorem Copy.inst (h : Copy a z t n p q) {σ τ}
    (l : Above n m σ) (r : Above n m τ) (j : ∀ i, i < n → Copy a z t m (σ i) (τ i)) :
    Copy a z t m (sub σ p) (sub τ q) := by
  induction h generalizing m σ τ with
  | bound k => exact j _ k
  | bare u => rw [sub,sub,l _,r.atMark]; exact .bare u
  | packet u c k =>
    rw [sub,sub,sub,l _,r.atMark,fixed c]
    exact .packet u c k
  | ground u w g =>
    rw [sub,l _,fixed g.closed]
    exact .ground u w g
  | abs _ ih =>
    apply Copy.abs
    apply ih l.more r.more
    intro i k; cases i with
    | zero => exact .bound (Nat.zero_lt_succ _)
    | succ i =>
      exact (j i (Nat.lt_of_succ_lt_succ k)).rename
        (higherSucc _) (fun _ u => Nat.succ_lt_succ u)
  | app _ _ f g => exact .app (f l r j) (g l r j)

theorem Copy.plug (h : Copy a z t (n+1) p q) (j : Copy a z t n r s) :
    Copy a z t n (sub (one r) p) (sub (one s) q) := by
  apply h.inst (aboveOne n _) (aboveOne n _)
  intro i k; cases i with
  | zero => exact j
  | succ i => exact .bound (Nat.lt_of_succ_lt_succ k)

theorem Copy.forward (h : Copy a z t n p q) (e : Par p r) : ∃ s, Par q s ∧ Copy a z t n r s := by
  induction h generalizing r with
  | bound k => cases e; exact ⟨_,idle _,.bound k⟩
  | bare k => cases e; exact ⟨_,idle _,.bare k⟩
  | packet u c k => cases e; exact ⟨_,idle _,.packet u c k⟩
  | ground u w g => cases e; exact ⟨_,idle _,.ground u w g⟩
  | abs _ ih =>
    cases e with
    | abs e =>
      obtain ⟨_,v,k⟩ := ih e
      exact ⟨_,.abs v,.abs k⟩
  | app f _ l j =>
    cases e with
    | app x y =>
      obtain ⟨_,v,k⟩ := l x
      obtain ⟨_,g,d⟩ := j y
      exact ⟨_,.app v g,.app k d⟩
    | beta x y =>
      obtain ⟨_,v,k⟩ := l (.abs x)
      obtain ⟨_,g,d⟩ := j y
      cases f
      cases v with
      | abs v =>
        cases k with
        | abs k => exact ⟨_,.beta v g,k.plug d⟩

theorem Copy.back (h : Copy a z t n p q) (e : Par q s) : ∃ r, Par p r ∧ Copy a z t n r s := by
  induction h generalizing s with
  | bound k => cases e; exact ⟨_,idle _,.bound k⟩
  | bare k => cases e; exact ⟨_,idle _,.bare k⟩
  | packet u c k =>
    cases e with
    | app v j =>
      cases v
      exact ⟨_,idle _,.packet u (parScope c j) (j.conv.symm.trans k)⟩
  | ground u w g => exact ⟨_,idle _,.ground u w (g.step e)⟩
  | abs _ ih =>
    cases e with
    | abs e =>
      obtain ⟨_,v,k⟩ := ih e
      exact ⟨_,.abs v,.abs k⟩
  | app f _ l j =>
    cases e with
    | app x y =>
      obtain ⟨_,v,k⟩ := l x
      obtain ⟨_,g,d⟩ := j y
      exact ⟨_,.app v g,.app k d⟩
    | beta x y =>
      obtain ⟨_,v,k⟩ := l (.abs x)
      obtain ⟨_,g,d⟩ := j y
      cases f with
      | abs =>
        cases v with
        | abs v => cases k with | abs k => exact ⟨_,.beta v g,k.plug d⟩
      | ground u w a =>
        cases v
        cases a.step (.abs x) with
        | hard _ e => exact (e _ (.refl _)).elim
        | soft c h =>
          rw [sub,fixed c]
          exact ⟨_,.app (.var _) g,.app (.ground u w (.hard c h)) d⟩

end FrontierResearch.Simple81.Length
