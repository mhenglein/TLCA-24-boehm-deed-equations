import FrontierResearch.Hierarchy.PointCurried

/-! At any arity k, the small head with k parameters and all tail
tags give readings of the original normal syntax. -/
namespace FrontierResearch.Hierarchy.Slide
open T Trace Layer Plotkin
open OpenLaw (Ctx enter ticket Op Le)
local infixl:72 " ⬝ " => T.ap

def actual (n k : Nat) (h : T) : Env := fun i => if i = n then curry k h else labels 1 i
def intended (n k : Nat) (σ : Env) : Env := fun i => if i = n then title k (σ i) else σ i

def plain : Action where
  act _ p := p
  inst _ _ := rfl
  congr := id

structure Interprets (m : Model) (n : Nat) : Prop where
  head : m.sem.y = ticket (m.env n)
  input : m.sem.entry = plain

variable {n k d : Nat} {p q x y h : T} {m : Model} {e : Ctx} {σ τ : Env}

theorem curryCongr (k) (g : x ≈β y) : curry k x ≈β curry k y := by
  have z := g.map (over k) (fun h => h.rename _)
  apply (wrap_iff ..).mpr
  have j := ((z.app z).app (Conv.refl (markers 4 2))).app (.refl (table k v))
  exact ((((z.app z).app (.refl _)).app (.refl _)).app
    ((j.app (.refl _)).app (.refl _))).app (.refl _)

def quoteBody (n k : Nat) (p : T) : Op where
  run h _ := sub (actual n k h) p
  subst σ h _ := by
    rw [subSub]
    apply congrArg (fun a => sub a p)
    funext i
    by_cases j : i = n
    · simp only [actual,if_pos j,subCurry]
    · simp only [actual,if_neg j,labels,fixed (tagClosed _)]
  congr g _ := by
    obtain ⟨_,s⟩ := Diagram.finiteScope p
    apply subCongr s
    intro i _
    by_cases j : i = n
    · simp only [actual,if_pos j]; exact curryCongr _ g
    · simp only [actual,if_neg j]; exact .refl _

theorem Read.normal (s : Scope n p) (g : Normal p)
    (a : ∀ i, i < n → Read m e d (some true) (σ i) (τ i) []) :
    Read m e d (some false) (sub σ p) (sub τ p) [] ∧
      (Head p → Read m e d (some true) (sub σ p) (sub τ p) []) := by
  induction p generalizing n e d σ τ with
  | v i => exact ⟨(a _ s).gen,fun _ => a _ s⟩
  | ap _ _ l r =>
    have b := ((l s.1 g.2.1 a).2 g.1).sapp (r s.2 g.2.2 a).1
    exact ⟨b.gen,fun _ => b⟩
  | lam _ ih =>
    refine ⟨.abs ?_,fun h => (h _ rfl).elim⟩
    apply (ih (n:=n+1) s g ?_).1
    intro i hi
    cases i with
    | zero => exact .name id
    | succ i => exact (a _ (by omega)).rise _

theorem Read.feed (a : Read m e d (some true) p x [])
    (b : ∀ i, i < k → Read m e d (some false) (σ i) (τ i) []) :
    Read m e d (some true) (FrontierResearch.feed k p σ) (FrontierResearch.feed k x τ) [] := by
  induction k generalizing p x with
  | zero => exact a
  | succ k ih => exact ih (a.sapp (b k (Nat.lt_succ_self _))) (fun i hi => b _ (by omega))

theorem Read.table (a : ∀ i, i < k → Read m e d (some false) (σ i) (τ i) []) :
    Read m e d (some false) (FrontierResearch.table k σ) (FrontierResearch.table k τ) [] :=
  .abs (Read.gen (Read.feed (.name (e:=enter e true) (i:=0) id)
    (fun i hi => (a i hi).rise true)))

theorem Read.wrap {f : Nat → T} (a : ∀ e d, Read m e d (some true) p (f d) []) (n) :
    ∀ e d, Read m e d (some true) (FrontierResearch.wrap n p)
      (FrontierResearch.wrap n (f (d+n))) [] := by
  induction n with
  | zero => exact a
  | succ n ih =>
    intro e d
    rw [show d+(n+1) = d+1+n by omega]
    exact .abs (ih _ _)

theorem shiftTitle (d k x) :
    over d (title k x) = wrap k (over (d+k) (ticket x) ⬝ table k v) := by
  rw [over,OpenLaw.asSub,title,subWrap,sub,over,Program.subUnder,← OpenLaw.asSub,renRen,
    tableSub,tableEq (τ:=v) (σ:=fun i => sub (under k (fun j => v (j+d))) (v i))
      (n:=k) (fun _ j => Diagram.localSlot _ j)]
  simp only [over,Nat.add_assoc]

theorem Interprets.read (a : Interprets m n) (k e d) :
    Read m e d (some true) (curry k (key m.code)) (over d (title k (m.env n))) [] := by
  rw [curry,shiftTitle,overClosed (cKey _),← a.head]
  apply Read.wrap (f:=fun i => over i m.sem.y ⬝ table k v)
  intro f i
  exact Read.seed (Read.table (fun _ _ => .name (by simp [Le]))) (by rw [a.input]; exact .refl _)

theorem Interprets.slot (a : Interprets m n) (k e d i) :
    Read m e d (some true) (actual n k (key m.code) i) (over d (intended n k m.env i)) [] := by
  by_cases g : i = n
  · subst i
    rw [actual,intended,if_pos rfl,if_pos rfl]
    exact a.read ..
  · rw [actual,intended,if_neg g,if_neg g]
    exact .atom _

theorem Interprets.body (a : Interprets m n) (k e d) (s : Normal p) :
    Read m e d (some false) (sub (actual n k (key m.code)) p)
      (over d (sub (intended n k m.env) p)) [] := by
  obtain ⟨_,c⟩ := Diagram.finiteScope p
  rw [over,renSub]
  exact (Read.normal c s (fun i _ => a.slot k e d i)).1

end FrontierResearch.Hierarchy.Slide
