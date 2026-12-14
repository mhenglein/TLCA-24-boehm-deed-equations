import FrontierResearch.Hierarchy.PointSplit

/-! At a leaf i use Kᵢ = λd.c d (d I) [i]. The only calls of c
on a selected argument are the calls arising in Kⱼ I when translating
a pair of leaves. Keep their head and the two identities as a parameter. -/
namespace FrontierResearch.Hierarchy.Fork
open T Rows Plotkin Trace Contexts
local infixl:72 " ⬝ " => T.ap

inductive Tree where
  | leaf (i : Nat)
  | node (f t : Tree)
  deriving DecidableEq

namespace Tree

def applyTo (a : Env) : Tree → T
  | leaf i => a i
  | node f t => applyTo a f ⬝ applyTo a t

def width : Tree → Nat
  | leaf i => i+1
  | node f t => max f.width t.width

def key (n m i : Nat) := lam (v (n+1) ⬝ v 0 ⬝ (v 0 ⬝ ident) ⬝ markers m i)
def flag (n) := v n ⬝ ident ⬝ ident

def wire (n m : Nat) (e : T) : Tree → T
  | leaf i => key n m i
  | node f t =>
    let u := wire n m e t
    match f with
    | leaf i =>
      let r := match t with
        | leaf j => e ⬝ markers m j
        | node .. => u ⬝ ident
      v n ⬝ u ⬝ r ⬝ markers m i
    | node .. => wire n m e f ⬝ u

def showTree (n m : Nat) : Tree → T
  | leaf i => lam (v (n+1) ⬝ v 0 ⬝ markers m i)
  | node f t =>
    let u := showTree n m t
    match f with
    | leaf i =>
      match t with
      | leaf j => v (n+1) ⬝ markers m j ⬝ markers m i
      | node .. => v n ⬝ u ⬝ markers m i
    | node .. => showTree n m f ⬝ u

def raw (n m) := wire n m (flag n)
def fresh (n m) := wire n m (flag (n+1))

variable {n m k i j : Nat} {p q r s : T} {f t : Tree} {ρ : Cast} {σ : Env}

theorem keyApp (h : i < m) (n t) :
    key n m i ⬝ t ≈β v n ⬝ t ⬝ (t ⬝ ident) ⬝ markers m i := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,fixed (selectorClosed h)]
  exact .refl _

theorem keyId (h : i < m) (n) :
    key n m i ⬝ ident ≈β flag n ⬝ markers m i :=
  (keyApp h n ident).trans (((Conv.refl _).app (identity ident)).app (.refl _))

theorem same (h : t.width ≤ m) (n) :
    t.applyTo (key n m) ≈β raw n m t := by
  induction t with
  | leaf => exact .refl _
  | node f t l r =>
    rw [width,Nat.max_le] at h
    apply Conv.trans ((l h.1).app (r h.2))
    cases f with
    | node => exact .refl _
    | leaf i =>
      apply Conv.trans (keyApp h.1 n _)
      cases t with
      | node => exact .refl _
      | leaf j => exact ((Conv.refl _).app (keyId h.2 n)).app (.refl _)

theorem wireHead (n m e f t) : Head (wire n m e (node f t)) := by
  cases f <;> simp [wire,Head]

theorem well (h : t.width ≤ m) (n) : Scope (n+1) (raw n m t) ∧ Normal (raw n m t) := by
  induction t with
  | leaf i =>
    have a := bigger (selectorClosed (show i < m from h)) (n+2)
    simp [raw,wire,key,ident,Head,a,(selectors m).nf i h]
  | node f t l r =>
    rw [width,Nat.max_le] at h
    obtain ⟨a,b⟩ := l h.1
    obtain ⟨c,d⟩ := r h.2
    cases f with
    | node => exact ⟨⟨a,c⟩,wireHead _ _ _ _ _,b,d⟩
    | leaf i =>
      have u := bigger (selectorClosed (show i < m from h.1)) (n+1)
      have z := (selectors m).nf i h.1
      cases t with
      | leaf j =>
        have w := bigger (selectorClosed (show j < m from h.2)) (n+1)
        have y := (selectors m).nf j h.2
        exact ⟨⟨⟨⟨Nat.lt_succ_self _,c⟩,by simp [flag,ident,w]⟩,u⟩,
          by simp [Head],⟨by simp [Head],⟨by simp [Head],trivial,d⟩,by simp [flag,ident,y,Head]⟩,z⟩
      | node =>
        exact ⟨⟨⟨⟨Nat.lt_succ_self _,c⟩,c,bigger DeedProbe.safeI.1 _⟩,u⟩,
          by simp [Head],⟨by simp [Head],⟨by simp [Head],trivial,d⟩,wireHead _ _ _ _ _,d,trivial⟩,z⟩

theorem routeClosed (c : Closed p) (n ρ) : route n ρ p = p := by
  simpa using (follows (n:=n) (ρ:=ρ) (σ:=v) (τ:=v) c (by intros; omega)).1

theorem clear (e : ρ n = .target) (m t) :
    bare ρ (raw n m t) = false ∧ selected ρ (raw n m t) = false := by
  induction t with
  | leaf => simp [raw,wire,key,bare,selected,castPad,e]
  | node f _ l _ =>
    cases f with
    | leaf => simp [raw,wire,selected,bare,e]
    | node => exact ⟨rfl,l.2⟩

theorem routeApp (n ρ p q) (h : bare ρ p = false) :
    route n ρ (p ⬝ q) = route n ρ p ⬝ route n ρ q := by simp [route,h]

theorem routeMore (n ρ p q r) :
    route n ρ (p ⬝ q ⬝ r) = route n ρ (p ⬝ q) ⬝ route n ρ r := rfl

theorem routeCall (e : ρ n = .target) (p) :
    route n ρ (v n ⬝ p) = choice n (selected ρ p) ⬝ route n ρ p := by
  simp [route,bare,e]

theorem move (h : t.width ≤ m) (e : ρ n = .target) :
    route n ρ (raw n m t) = fresh n m t := by
  induction t with
  | leaf i =>
    simp [raw,fresh,wire,key,route,bare,castUp,e,Role.shift,Role.orig,selected,choice,
      routeClosed (selectorClosed (show i < m from h)),routeClosed DeedProbe.safeI.1]
  | node f t l r =>
    rw [width,Nat.max_le] at h
    have a := clear e m t
    have b := clear e m f
    specialize r h.2
    specialize l h.1
    simp only [raw,fresh] at a b l r ⊢
    cases f with
    | node => rw [wire,wire,route,b.1,l,r]; rfl
    | leaf i =>
      have u := routeClosed (selectorClosed (show i < m from h.1)) n ρ
      cases t with
      | leaf j =>
        have w := routeClosed (selectorClosed (show j < m from h.2)) n ρ
        rw [wire,routeMore,routeMore,routeCall e,a.2,r,u,
          show flag n = v n ⬝ ident ⬝ ident from rfl,routeMore,w,
          routeMore,routeCall e,routeClosed DeedProbe.safeI.1]
        rfl
      | node =>
        rw [wire,routeMore,routeMore,routeCall e,a.2,r,u,routeApp _ _ _ _ a.1,r,
          routeClosed DeedProbe.safeI.1]
        rfl

theorem apEq (a : p = q) (b : r = s) : p ⬝ r = q ⬝ s := by rw [a,b]

theorem wireRise (h : t.width ≤ m) (e n) :
    wk (wire n m e t) = wire (n+1) m (wk e) t := by
  induction t with
  | leaf i =>
    simp [wire,key,wk,up,ident,fixedRen (selectorClosed (show i < m from h))]
  | node f t l r =>
    rw [width,Nat.max_le] at h
    specialize r h.2
    specialize l h.1
    cases f with
    | node => exact apEq l r
    | leaf i =>
      have a := fixedRen (selectorClosed (show i < m from h.1)) Nat.succ
      cases t with
      | node =>
        exact apEq (apEq (apEq rfl r) (apEq r rfl)) a
      | leaf j =>
        exact apEq (apEq (apEq rfl r) (apEq rfl
          (fixedRen (selectorClosed (show j < m from h.2)) Nat.succ))) a

theorem wireSub (h : t.width ≤ m) (g : σ n = v n) (b : sub σ p ≈β q) :
    sub σ (wire n m p t) ≈β wire n m q t := by
  induction t with
  | leaf i =>
    simp only [wire,key,sub,fixed (selectorClosed (show i < m from h)),ext,g]
    exact .refl _
  | node f t l r =>
    rw [width,Nat.max_le] at h
    specialize r h.2
    specialize l h.1
    cases f with
    | node => exact l.app r
    | leaf i =>
      have a : sub σ (markers m i) ≈β markers m i := by
        rw [fixed (selectorClosed (show i < m from h.1))]
        exact .refl _
      have y : sub σ (v n) ≈β v n := by rw [sub,g]; exact .refl _
      cases t with
      | node => exact ((y.app r).app (r.app (.refl _))).app a
      | leaf j =>
        have z : sub σ (markers m j) ≈β markers m j := by
          rw [fixed (selectorClosed (show j < m from h.2))]
          exact .refl _
        exact ((y.app r).app (b.app z)).app a

theorem interpret (h : t.width ≤ m) (n) :
    Read n (wire n m (v (n+1)) t) (showTree n m t) := by
  induction t with
  | leaf i =>
    have z : Read (n+1) (v 0) (v 0) := .name (by simp [Ordinary])
    exact .abs (.app (.first z (.app z (.plain (bigger DeedProbe.safeI.1 _))))
        (.plain (bigger (selectorClosed h) _)))
  | node f t l r =>
    rw [width,Nat.max_le] at h
    specialize r h.2
    specialize l h.1
    cases f with
    | node => exact .app l r
    | leaf i =>
      have a := Read.plain (bigger (selectorClosed (show i < m from h.1)) n)
      cases t with
      | leaf j =>
        exact .app (.labelled r (.plain (bigger (selectorClosed h.2) n))) a
      | node =>
        exact .app (.first r (.app r (.plain (bigger DeedProbe.safeI.1 n)))) a

end Tree
end FrontierResearch.Hierarchy.Fork
