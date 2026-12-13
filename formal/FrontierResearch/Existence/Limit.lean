import FrontierResearch.Existence.Adaptive
import FrontierResearch.Singleton

/-! Pointwise termination on all total reply functions would suffice
to stop at the limit below. A promise of genuine inputs changes this. -/
namespace FrontierResearch.Existence
open Diagram

abbrev Reply := T → Prop
def oracle (c : Env) (p q : T) : Reply := Solves (normalized c p) (normalized c q)

def Gap (m : Nat) (p q r : T) :=
  Domain m p ∧ Domain m q ∧ Domain m r ∧ Single m p q ∧ ¬ HasSolution m p r

def Hard (m : Nat) (c : Env) (D : Reply → Prop) :=
  ∀ ss : List T, ∃ p q r, Gap m p q r ∧ D (oracle c p q) ∧
    ∀ s ∈ ss, oracle c p q s ↔ oracle c p r s

theorem Hard.split {m c D} (h : Hard m c D) (s : T) :
    ∃ b : Prop, Hard m c (fun f => D f ∧ (f s ↔ b)) := by
  classical
  by_cases yes : Hard m c (fun f => D f ∧ (f s ↔ True))
  · exact ⟨True,yes⟩
  obtain ⟨ts,bad⟩ := Classical.not_forall.mp yes
  refine ⟨False,?_⟩
  intro ss
  obtain ⟨p,q,r,e,d,a⟩ := h (ts ++ ss)
  refine ⟨p,q,r,e,⟨d,iff_false_intro ?_⟩,fun u v => a u (List.mem_append_right ts v)⟩
  exact fun j => bad ⟨p,q,r,e,⟨d,iff_true_intro j⟩,fun u v => a u (List.mem_append_left ss v)⟩

noncomputable def term (k : Nat) : T := by
  classical
  exact if h : ∃ t, number t = k then Classical.choose h else ident

theorem termNumber (t) : term (number t) = t := by
  have h : ∃ u, number u = number t := ⟨t,rfl⟩
  unfold term
  rw [dif_pos h]
  exact numberInj (Classical.choose_spec h)

/-- One possibly unrealizable reply lies in the closure of both classes. -/
theorem limit (n : Nat) (c : Env) :
    ∃ z : Reply, ∀ ss : List T, ∃ p q r, Gap (n+2) p q r ∧
      ∀ s ∈ ss, (oracle c p q s ↔ z s) ∧ (oracle c p r s ↔ z s) := by
  let F := {D : Reply → Prop // Hard (n+2) c D}
  have start : Hard (n+2) c (fun _ => True) := by
    intro ss
    obtain ⟨p,q,r,a,b,d,e,f,g⟩ := finite n c ss
    exact ⟨p,q,r,⟨a,b,d,e,f⟩,trivial,g⟩
  let bit (k : Nat) (d : F) := Classical.choose (d.property.split (term k))
  let next (k : Nat) (d : F) : F := ⟨fun f => d.val f ∧ (f (term k) ↔ bit k d),
    Classical.choose_spec (d.property.split (term k))⟩
  let chain : Nat → F := Nat.rec ⟨_,start⟩ next
  let z (s : T) := bit (number s) (chain (number s))
  have fixedBit (s : T) (k : Nat) (a : number s < k) (f : Reply) (h : (chain k).val f) :
      f s ↔ z s := by
    induction k with
    | zero => omega
    | succ k ih =>
      change (chain k).val f ∧ (f (term k) ↔ bit k (chain k)) at h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with e|lt
      · subst k
        rw [termNumber] at h
        exact h.2
      · exact ih lt h.1
  refine ⟨z,?_⟩
  intro ss
  obtain ⟨k,b⟩ := common (F:=fun s j => number s < j) ss
    (fun s _ => ⟨number s+1,fun _ a => a⟩)
  obtain ⟨p,q,r,e,d,a⟩ := (chain k).property ss
  refine ⟨p,q,r,e,?_⟩
  intro s hs
  have t := fixedBit s k (b k (Nat.le_refl _) s hs) _ d
  exact ⟨t,(a s hs).symm.trans t⟩

/-- Stopping at f leaves a finite certificate, namely the queries on that run. -/
def LocalAt (answer : Reply → Prop) (f : Reply) :=
  ∃ ss : List T, ∀ g : Reply, (∀ s ∈ ss, g s ↔ f s) → (answer g ↔ answer f)

theorem total (n : Nat) (c : Env) (answer : Reply → Prop) (stop : ∀ f, LocalAt answer f) :
    ¬ ∀ p q, Promise (n+2) p q → (answer (oracle c p q) ↔ HasSolution (n+2) p q) := by
  intro ok
  obtain ⟨z,l⟩ := limit n c
  obtain ⟨ss,k⟩ := stop z
  obtain ⟨p,q,r,⟨a,b,d,e,f⟩,h⟩ := l ss
  have yes := (ok p q ⟨a,b,.inl e⟩).mpr e.existsSolution
  have t := (k _ fun s hs => (h s hs).1).mp yes
  exact f ((ok p r ⟨a,d,.inr f⟩).mp ((k _ fun s hs => (h s hs).2).mpr t))

end FrontierResearch.Existence
