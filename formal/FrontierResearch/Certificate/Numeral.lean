import FrontierResearch.Certificate.Simulate
import FrontierResearch.Certificate.Tags
import FrontierResearch.Reuse.Reflection

/-! A commuting term that specializes to the variable at identity is
pointwise a finite Church numeral. No normalization hypothesis on U. -/
namespace FrontierResearch.Period
open T Probe Rows Church HeadEval
local infixl:72 " ⬝ " => T.ap

def eraseS : Env := fun i => if i = 1 then ident else v i
def advance : Env := fun i => if i = 0 then v 1 ⬝ v 0 else v i
def Recurrence (t : T) := sub advance t ≈β v 1 ⬝ t

theorem tooMany {f x y z} (h : Rigid f) (ys : List T) :
    ¬ stack (f ⬝ x ⬝ y) ys ≈β v 1 ⬝ z := by
  induction ys generalizing f x y with
  | nil =>
    intro j
    exact Reuse.appVar h (cancel (rigidApp h x) (rigidVar _) j).1
  | cons _ _ ih => exact ih (rigidApp h x)

/-- Follow the head machine on t[I/s] while keeping t unevaluated at s.
If the head is s, cancellation forces exactly one argument. Popping the
identity at this point strictly decreases the remaining evaluation. -/
theorem iterateOfEval {n t xs} (e : Eval (sub eraseS t) (xs.map (sub eraseS)) n)
    (h : Recurrence (stack t xs)) :
    ∃ j, stack t xs ≈β times (v 1) (v 0) j := by
  induction n using Nat.strongRecOn generalizing t xs with
  | ind n ih =>
    cases t with
    | ap f a =>
      rw [sub] at e
      cases e with
      | push g => exact ih _ (Nat.lt_succ_self _) (t:=f) (xs:=a::xs) g h
    | lam p =>
      rw [sub] at e
      cases xs with
      | nil => cases e
      | cons x xs =>
        rw [List.map_cons] at e
        cases e with
        | pop g =>
          rw [betaSub] at g
          have r : stack (lam p) (x::xs) ≈β stack (sub (one x) p) xs :=
            stackCongr (Par.beta (idle p) (idle x)).conv xs
          obtain ⟨j,a⟩ := ih _ (Nat.lt_succ_self _) g
            (((r.inst advance).symm.trans h).trans ((Conv.refl _).app r))
          exact ⟨j,r.trans a⟩
    | v i =>
      by_cases eq : i = 1
      · subst i
        change Eval (lam (v 0)) _ _ at e
        cases xs with
        | nil => cases e
        | cons u xs =>
          rw [List.map_cons] at e
          cases xs with
          | cons y ys =>
            unfold Recurrence at h
            rw [stackMap,List.map_cons,List.map_cons] at h
            exact (tooMany (x:=sub advance u) (y:=sub advance y) (rigidVar 1)
              (ys.map (sub advance)) h).elim
          | nil =>
            cases e with
            | pop g =>
              have recu : Recurrence u := (cancel (rigidVar 1) (rigidVar 1)
                (x:=sub advance u) (y:=v 1 ⬝ u) h).2
              obtain ⟨j,l⟩ := ih _ (Nat.lt_succ_self _) (t:=u) (xs:=[]) g recu
              exact ⟨j+1,(Conv.refl _).app l⟩
      · simp only [sub,eraseS,if_neg eq] at e
        cases xs with
        | nil => cases e; exact ⟨0,.refl _⟩
        | cons => cases e

def Represents (u : T) (j : Nat) := ∀ f p, u ⬝ f ⬝ p ≈β times f p j

theorem numeralOfTests {u} (cu : Closed u) (h : Commutes u) (g : AtId u) :
    ∃ j, Represents u j := by
  let t := u ⬝ v 1 ⬝ v 0
  have a : sub eraseS t ≈β v 0 := by
    simp only [t,sub,fixed cu]
    exact g
  have b : Recurrence t := by
    simp only [Recurrence,t,sub,fixed cu]
    exact h
  obtain ⟨_,e⟩ := reach a
  obtain ⟨j,d⟩ := iterateOfEval (t:=t) (xs:=[]) e b
  change t ≈β times (v 1) (v 0) j at d
  refine ⟨j,?_⟩
  intro f p
  have r := d.inst (FrontierResearch.push p (one f))
  simp only [t,iterSub,sub,fixed cu] at r
  exact r

end FrontierResearch.Period
