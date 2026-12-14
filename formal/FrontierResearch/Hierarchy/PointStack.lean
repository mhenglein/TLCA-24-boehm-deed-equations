import FrontierResearch.Hierarchy.PointInitial

/-! A prefix can have several readings. Each specifies arguments
still expected before its declared meaning becomes available.
Compare readings on all completions common to both. -/
namespace FrontierResearch.Hierarchy.Slide
open T Trace
local infixl:72 " ⬝ " => T.ap

abbrev Stack := List T

def run (p : T) : Stack → T
  | [] => p
  | q :: l => run (p ⬝ q) l

inductive Same : Stack → Stack → Prop
  | nil : Same [] []
  | cons {p q l r} : p ≈β q → Same l r → Same (p :: l) (q :: r)

variable {l r u v' : Stack} {p q x y a b : T} {σ : Env}

theorem Same.refl (l) : Same l l := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.refl _) ih

theorem Same.symm (h : Same l r) : Same r l := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons e.symm ih

theorem Same.trans (h : Same l r) (g : Same r u) : Same l u := by
  induction h generalizing u with
  | nil => exact g
  | cons e _ ih => cases g with | cons f w => exact .cons (e.trans f) (ih w)

theorem Same.append (h : Same l r) (g : Same u v') : Same (l ++ u) (r ++ v') := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e ih

theorem Same.drop (l) (h : Same (l ++ r) (l ++ u)) : Same r u := by
  induction l with
  | nil => exact h
  | cons _ _ ih => cases h with | cons _ w => exact ih w

theorem Same.split (l) (h : Same (l ++ r) u) :
    ∃ t s, u = t ++ s ∧ Same l t ∧ Same r s := by
  induction l generalizing u with
  | nil => exact ⟨[],_,rfl,.nil,h⟩
  | cons _ _ ih =>
    cases h with
    | cons e w =>
      obtain ⟨_,_,rfl,b,g⟩ := ih w
      exact ⟨_::_,_,rfl,.cons e b,g⟩

theorem Same.inst (h : Same l r) (σ) : Same (l.map (sub σ)) (r.map (sub σ)) := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (e.inst _) ih

theorem runAppend (p l r) : run p (l ++ r) = run (run p l) r := by
  induction l generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem runSub (σ p l) : sub σ (run p l) = run (sub σ p) (l.map (sub σ)) := by
  induction l generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem runCongr (e : p ≈β q) (h : Same l r) : run p l ≈β run q r := by
  induction h generalizing p q with
  | nil => exact e
  | cons f _ ih => exact ih (e.app f)

def Compatible (l : Stack) (x : T) (r : Stack) (y : T) :=
  ∀ u w, Same (l ++ u) (r ++ w) → run x u ≈β run y w

theorem Compatible.symm (h : Compatible l x r y) : Compatible r y l x :=
  fun _ _ g => (h _ _ g.symm).symm

theorem Compatible.done (h : Compatible [] x [] y) : x ≈β y := h [] [] .nil

theorem Compatible.full (h : x ≈β y) : Compatible [] x [] y :=
  fun _ _ g => runCongr h g

theorem Compatible.add (h : Compatible l x r y) (s) :
    Compatible (s ++ l) x (s ++ r) y := by
  intro u w g
  rw [List.append_assoc,List.append_assoc] at g
  exact h _ _ (g.drop _)

theorem Compatible.delay (h : Compatible [] p r y) (e : p ≈β run x s) :
    Compatible [] x (s ++ r) y := by
  intro u w f
  rw [List.append_assoc] at f
  obtain ⟨t,b,g,j,k⟩ := f.symm.split s
  simp only [List.nil_append] at g
  rw [g,runAppend]
  exact (runCongr ((runCongr (.refl x) j.symm).trans e.symm) (.refl b)).trans (h b w k.symm)

theorem Compatible.take (h : Compatible (a :: l) x (b :: r) y) (e : a ≈β b) :
    Compatible l x r y := fun _ _ f => h _ _ (.cons e f)

theorem Compatible.apply (h : Compatible [] x (a :: r) y) (e : p ≈β a) :
    Compatible [] (x ⬝ p) r y := fun _ _ f => h (_::_) _ (.cons e f)

end FrontierResearch.Hierarchy.Slide
