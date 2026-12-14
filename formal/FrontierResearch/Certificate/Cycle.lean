import FrontierResearch.Certificate.Returns

/-! Strong reductions can unfold the delayed operator underneath its
binder. Each such unfolding contributes a full period. -/

namespace FrontierResearch.Period
open T FrontierResearch.Church
local infixl:72 " ⬝ " => T.ap

def rotor (k : Nat) :=
  lam (lam (times (v 0) (ap (ap (v 1) (v 1)) (v 0)) k))

theorem rotorClosed (k) : Closed (rotor k) := by
  change Scope 2 (times (v 0) (ap (ap (v 1) (v 1)) (v 0)) k)
  induction k with
  | zero => simp
  | succ k ih => simp [times, ih]

theorem turn (k) (z : T) :
    ap (ap (rotor k) (rotor k)) z ≈β
      times z (ap (ap (rotor k) (rotor k)) z) k := by
  have step (f : T) (j : Nat) :
      sub (push z (push f v))
        (times (v 0) (ap (ap (v 1) (v 1)) (v 0)) j) =
      times z (ap (ap f f) z) j := by
    induction j with
    | zero => simp [times, push, sub]
    | succ j ih =>
      change z ⬝ sub (push z (push f v))
          (times (v 0) (ap (ap (v 1) (v 1)) (v 0)) j) =
        z ⬝ times z (ap (ap f f) z) j
      rw [ih]
  let a : Env := push z (push (rotor k) v)
  have e := full 2 (times (v 0) (ap (ap (v 1) (v 1)) (v 0)) k) a
  change ap (ap (rotor k) (rotor k)) z ≈β
    sub a (times (v 0) (ap (ap (v 1) (v 1)) (v 0)) k) at e
  rw [show a = push z (push (rotor k) v) by rfl, step (rotor k) k] at e
  exact e

theorem peelTimes {x y : T} (d : Nat) (h : Par (times (v 0) x d) y) :
    ∃ z, Par x z ∧ y = times (v 0) z d := by
  induction d generalizing y with
  | zero => exact ⟨_,h,rfl⟩
  | succ _ ih =>
    rw [times] at h
    cases h with
    | app a b => cases a; obtain ⟨_,e,rfl⟩ := ih b; exact ⟨_,e,rfl⟩

inductive Cycle (k : Nat) : T → Prop where
  | base : Cycle k (rotor k ⬝ rotor k)
  | more {f} : Cycle k f → (n : Nat) →
      Cycle k (lam (times (v 0) (f ⬝ v 0) ((n+1)*k)))

theorem Cycle.closed {k f} (h : Cycle k f) : Closed f := by
  induction h with
  | base => exact ⟨rotorClosed k,rotorClosed k⟩
  | @more f _ n ih =>
    have cl := scopeRen (m:=1) (r:=id) ih (by intros;omega)
    rw [fixedRen ih] at cl
    have a (j) : Scope 1 (times (v 0) (f ⬝ v 0) j) := by
      induction j with
      | zero => exact ⟨cl,by simp⟩
      | succ _ l => exact ⟨by simp,l⟩
    exact a _

theorem rotorNormal (k) : Normal (rotor k) := by
  unfold rotor
  simp only [Normal]
  induction k with
  | zero => simp [Head]
  | succ _ ih => simp [Head,ih]

theorem baseStep {k g} (h : Par (rotor k ⬝ rotor k) g) : Cycle k g := by
  cases h with
  | app a b =>
    rw [still (rotorNormal _) a,still (rotorNormal _) b]
    exact .base
  | beta a b =>
    have c := still (rotorNormal k) (Par.abs a)
    rw [lam.inj c,still (rotorNormal _) b]
    have w : ext (one (rotor k)) 1 = rotor k := fixedRen (rotorClosed k) _
    simp only [sub,iterSub,w]
    have l := Cycle.more (Cycle.base (k:=k)) 0
    rw [Nat.one_mul] at l
    exact l

theorem cycleFacts {k f} (h : Cycle k f) :
    (∀ g, Par f g → Cycle k g) ∧
    (∀ y, Par (f ⬝ v 0) y → ∃ l g, Cycle k g ∧ y = times (v 0) (g ⬝ v 0) (l*k)) := by
  induction h with
  | base =>
    refine ⟨fun _ => baseStep,?_⟩
    intro y e
    cases e with
    | app a b => cases b; exact ⟨0,_,baseStep a,by rw [Nat.zero_mul]; rfl⟩
  | @more f h n ih =>
    have body {u} (p : Par (times (v 0) (f ⬝ v 0) ((n+1)*k)) u) :
        ∃ m g, Cycle k g ∧ u = times (v 0) (g ⬝ v 0) ((m+1)*k) := by
      obtain ⟨_,a,rfl⟩ := peelTimes _ p
      obtain ⟨i,g,c,rfl⟩ := ih.2 _ a
      refine ⟨i+n,g,c,?_⟩
      rw [← iterAdd,← Nat.add_mul,Nat.add_assoc]
    have step {g} (p : Par (lam (times (v 0) (f ⬝ v 0) ((n+1)*k))) g) :
        Cycle k g := by
      cases p with
      | abs a =>
        obtain ⟨m,_,c,rfl⟩ := body a
        exact .more c m
    refine ⟨fun _ => step,?_⟩
    intro y e
    cases e with
    | app a b => cases b; exact ⟨0,_,step a,by rw [Nat.zero_mul]; rfl⟩
    | beta a b =>
      cases b
      obtain ⟨m,g,c,rfl⟩ := body a
      exact ⟨m+1,g,c,by rw [iterSub,sub,sub,fixed c.closed]; rfl⟩

end FrontierResearch.Period
