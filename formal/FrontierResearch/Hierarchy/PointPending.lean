import FrontierResearch.Hierarchy.PointLift

/-! Projecting away an expansion with a marked last argument.
The marker is the variable at index n. Ordinary external parameters
of the application will be at smaller indices or locally bound.
The two simultaneous judgements share the operations on binders. -/
namespace FrontierResearch.Hierarchy.FinalSlot
open T Rows Trace Plotkin Layer
local infixl:72 " ⬝ " => T.ap

/-- False gives the reading, true requires a lambda as soon as the
source ceases to mention the marker. In the last clause the marker
is still in the final argument. -/
inductive Link : Bool → Nat → T → T → Prop where
  | name {n i} : i < n → Link false n (v i) (v i)
  | mark {n} : Link false n (v n) ident
  | abs {n p q} : Link false (n+1) p q → Link false n (lam p) (lam q)
  | app {n p q r s} : Link false n p q → Link false n r s →
      Link false n (p ⬝ r) (q ⬝ s)
  | pad {n p q} : Link false (n+1) p (wk q ⬝ v 0) →
      Link true (n+1) p (wk q) → Link false n (lam p) q
  | eqv {b n p q r} : Link b n p q → q ≈β r → Link b n p r
  | ready {n p q} : Link true n p (lam q)
  | under {n p q} : Link true (n+1) p (wk q) → Link true n (lam p) q
  | drop {n p q s} : Link true n p (q ⬝ s) → Link true n p q
  | last {n p q r s} : Link false n p q → Link false n r s →
      Link true n (p ⬝ (v n ⬝ r)) q

abbrev Read := Link false
abbrev Pending := Link true

variable {b : Bool} {n m : Nat} {p q r s : T}

theorem liftRen (f : Nat → Nat) (p) : ren (up f) (wk p) = wk (ren f p) := by
  unfold wk
  rw [renRen,renRen]
  rfl

theorem Link.rename (h : Link b n p q) {f : Nat → Nat}
    (k : Higher n m f) (a : ∀ i, i < n → f i < m) :
    Link b m (ren f p) (ren f q) := by
  have nextA {n m} {f : Nat → Nat} (e : ∀ i, i < n → f i < m) :
      ∀ i, i < n+1 → up f i < m+1 := by
    intro i j
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (e i (by omega))
  induction h generalizing m f with
  | name i => exact .name (a _ i)
  | mark =>
    rw [ren,k.atMark,fixedRen (show Closed ident by simp [Closed,ident])]
    exact .mark
  | abs _ ih => exact .abs (ih k.more (nextA a))
  | app _ _ l r => exact .app (l k a) (r k a)
  | pad _ _ l r =>
    apply Link.pad
    · simpa only [ren,liftRen,up] using l k.more (nextA a)
    · simpa only [liftRen] using r k.more (nextA a)
  | eqv _ e ih => exact .eqv (ih k a) (e.map (ren f) (fun j => j.rename _))
  | ready => exact .ready
  | under _ ih =>
    apply Link.under
    simpa only [liftRen] using ih k.more (nextA a)
  | drop _ ih => exact .drop (ih k a)
  | last _ _ l r =>
    simp only [ren,k.atMark]
    exact .last (l k a) (r k a)

theorem Link.rise (h : Link b n p q) : Link b (n+1) (wk p) (wk q) :=
  h.rename (higherSucc _) (fun _ j => Nat.succ_lt_succ j)

theorem Link.subst (h : Link b n p q) {σ τ : Env}
    (z : Above n m σ) (a : ∀ i, i < n → Read m (σ i) (τ i)) :
    Link b m (sub σ p) (sub τ q) := by
  have nextA {n m} {σ τ : Env} (e : ∀ i, i < n → Read m (σ i) (τ i)) :
      ∀ i, i < n+1 → Read (m+1) (ext σ i) (ext τ i) := by
    intro i j
    cases i with
    | zero => exact .name (Nat.zero_lt_succ _)
    | succ i => exact (e i (by omega)).rise
  induction h generalizing m σ τ with
  | name i => exact a _ i
  | mark =>
    rw [sub,z.atMark,fixed (show Closed ident by simp [Closed,ident])]
    exact .mark
  | abs _ ih => exact .abs (ih z.more (nextA a))
  | app _ _ l r => exact .app (l z a) (r z a)
  | pad _ _ l r =>
    apply Link.pad
    · simpa only [sub,throughWk,ext] using l z.more (nextA a)
    · simpa only [throughWk] using r z.more (nextA a)
  | eqv _ e ih => exact .eqv (ih z a) (e.inst τ)
  | ready => exact .ready
  | under _ ih =>
    apply Link.under
    simpa only [throughWk] using ih z.more (nextA a)
  | drop _ ih => exact .drop (ih z a)
  | last _ _ l r =>
    simp only [sub,z.atMark]
    exact .last (l z a) (r z a)

theorem Link.beta (h : Link b (n+1) p q) (j : Read n r s) :
    Link b n (sub (one r) p) (sub (one s) q) := by
  apply h.subst (aboveOne _ _)
  intro i l
  cases i with
  | zero => exact j
  | succ i => exact .name (Nat.lt_of_succ_lt_succ l)

end FrontierResearch.Hierarchy.FinalSlot
