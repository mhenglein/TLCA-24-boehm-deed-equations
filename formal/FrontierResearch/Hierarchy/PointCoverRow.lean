import FrontierResearch.Hierarchy.PointFresh
import FrontierResearch.Hierarchy.PointSeeds

/-! Convert an actual normal input to the two readings from the
pointwise hypotheses on the environment. -/
namespace FrontierResearch.Hierarchy.Stock
open T Rows Trace
local infixl:72 " ⬝ " => T.ap

def Matches (R : T → Prop) (a : T) (n : Nat) (p u : T) := ∃ j, View R a n j p u

def Fits (R : T → Prop) (a : T) (n m : Nat) (σ τ : Env) :=
  ∀ i, i < m → Matches R a n (σ i) (τ i) ∧ Rigid (σ i)

variable {R : T → Prop} {a p u : T} {n m k : Nat} {j : Bool} {σ τ : Env}

theorem View.rename (h : View R a n j p u) (z : ∀ t, R t → Closed t) (c : Closed a)
    {ρ} (d : ρ n = k) : View R a k j (ren ρ p) (ren ρ u) := by
  induction h generalizing ρ k with
  | base y => rw [fixedRen (z _ y)]; exact .base y
  | localName => exact .localName _
  | token => rw [fixedRen c,ren,d]; exact .token _
  | abs _ ih =>
    apply View.abs
    exact ih (by simp [up,d])
  | @app n j k p q _ _ r l f i t =>
    apply View.app _ (i d) (t d)
    intro b e
    obtain ⟨_,_,_,s,a⟩ := e
    obtain ⟨_,w,_⟩ := peelLam a
    obtain ⟨t,h,v⟩ := Seeds.backRen s
    rw [w] at v
    cases t with
    | v | ap => contradiction
    | lam => exact r _ h.conv

theorem Fits.more (h : Fits R a n m σ τ) (z : ∀ t, R t → Closed t) (c : Closed a) :
    Fits R a (n+1) (m+1) (ext σ) (ext τ) := by
  intro i hi
  cases i with
  | zero => exact ⟨⟨_,.localName _⟩,rigidVar _⟩
  | succ i =>
    obtain ⟨⟨_,p⟩,r⟩ := h i (by omega)
    refine ⟨⟨_,p.rename z c (ρ:=Nat.succ) rfl⟩,?_⟩
    intro t e
    have j := e.inst (one ident)
    change sub (one ident) (wk (σ i)) ≈β _ at j
    rw [dropWk] at j
    exact r _ j

theorem cover (z : ∀ t, R t → Closed t) (c : Closed a) (h : Fits R a n m σ τ)
    (s : Scope m p) (j : Normal p) :
    Matches R a n (sub σ p) (sub τ p) ∧ (Head p → Rigid (sub σ p)) := by
  induction p generalizing m n σ τ with
  | v i => exact ⟨(h i s).1,fun _ => (h i s).2⟩
  | lam _ ih =>
    obtain ⟨⟨_,f⟩,_⟩ := ih (h.more z c) s j
    exact ⟨⟨_,.abs f⟩,fun k => (k _ rfl).elim⟩
  | ap _ _ ih it =>
    obtain ⟨⟨_,f⟩,r⟩ := ih h s.1 j.2.1
    obtain ⟨⟨_,g⟩,_⟩ := it h s.2 j.2.2
    exact ⟨⟨_,.app (r j.1) f g⟩,fun _ => rigidApp (r j.1) _⟩

theorem regular (z : ∀ t, R t → Closed t) (c : Closed a) (j : Normal p) :
    Matches R a n p p := by
  obtain ⟨m,s⟩ := Diagram.finiteScope p
  have h : Fits R a n m v v := fun _ _ => ⟨⟨_,.localName _⟩,rigidVar _⟩
  simpa only [subId] using (cover z c h s j).1

end FrontierResearch.Hierarchy.Stock
