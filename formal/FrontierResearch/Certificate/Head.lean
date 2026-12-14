import FrontierResearch.Beta

/-! Indexed parallel beta reduction after Accattoli, Faggian and
Guerrieri, §3, Lemma 9. The cost of substituting many terms at once
is a weighted sum over occurrences in the *target* term. -/
namespace FrontierResearch.HeadEval
open T

inductive Eval : T → List T → Nat → Prop where
  | done : Eval (v 0) [] 0
  | push : Eval p (a :: xs) n → Eval (ap p a) xs (n+1)
  | pop : Eval (sub (one a) p) xs n → Eval (lam p) (a :: xs) (n+1)

def pushCost (z : Nat) (k : Nat → Nat) : Nat → Nat
  | 0 => z
  | i+1 => k i

def cost (k : Nat → Nat) : T → Nat
  | v i => k i
  | ap p q => cost k p + cost k q
  | lam p => cost (pushCost 0 k) p

def unit0 := pushCost 1 (fun _ => 0)
abbrev occ0 := cost unit0

theorem cost_ren (k : Nat → Nat) (r : Nat → Nat) (p : T) :
    cost k (ren r p) = cost (fun i => k (r i)) p := by
  induction p generalizing k r with
  | v => rfl
  | ap _ _ f a => simp [cost,f,a]
  | lam _ ih =>
    simp only [ren,cost,ih]
    congr 1
    funext i
    cases i <;> rfl

theorem cost_sub (k : Nat → Nat) (s : Env) (p : T) :
    cost k (sub s p) = cost (fun i => cost k (s i)) p := by
  induction p generalizing k s with
  | v => rfl
  | ap _ _ f a => simp [cost,f,a]
  | lam _ ih =>
    simp only [sub,cost,ih]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [ext,cost_ren]; rfl

theorem costZero (q) : cost (fun _ => 0) q = 0 := by
  have z : pushCost 0 (fun _ => 0) = fun _ => 0 := by funext i; cases i <;> rfl
  induction q with
  | v => rfl
  | ap _ _ f a => simp [cost,f,a]
  | lam _ b => rw [cost,z,b]

theorem costLinear (k l : Nat → Nat) (j) (q : T) :
    cost (fun i => k i + l i * j) q = cost k q + cost l q * j := by
  induction q generalizing k l with
  | v => rfl
  | ap _ _ f a => simp only [cost,f,a,Nat.add_mul]; omega
  | lam _ b =>
    have e : pushCost 0 (fun i => k i + l i * j) =
        fun i => pushCost 0 k i + pushCost 0 l i * j := by
      funext i
      cases i with
      | zero => simp [pushCost]
      | succ => rfl
    simp only [cost,e,b]

theorem cost_insert (x : Nat) (k : Nat → Nat) (q : T) :
    cost (pushCost x k) q = cost (pushCost 0 k) q + occ0 q * x := by
  rw [occ0,← costLinear]
  congr 1
  funext i
  cases i <;> simp [unit0,pushCost]

theorem costOne (k : Nat → Nat) (b q : T) :
    cost k (sub (one b) q) = cost (pushCost 0 k) q + occ0 q * cost k b := by
  rw [cost_sub,← cost_insert]
  congr 1
  funext i
  cases i <;> rfl

theorem occRen (r) (q) : occ0 (ren (up r) q) = occ0 q := by
  rw [occ0,cost_ren]
  exact congrArg (fun k => cost k q) (by funext i; cases i <;> rfl)

theorem occSub (s) (q) : occ0 (sub (ext s) q) = occ0 q := by
  rw [occ0,cost_sub]
  apply congrArg (fun k => cost k q)
  funext i
  cases i with
  | zero => rfl
  | succ => rw [ext,cost_ren]; exact costZero _

inductive Weight : T → T → Nat → Prop where
  | var (i) : Weight (v i) (v i) 0
  | app : Weight p q i → Weight a b j → Weight (ap p a) (ap q b) (i+j)
  | abs : Weight p q i → Weight (lam p) (lam q) i
  | beta : Weight p q i → Weight a b j →
      Weight (ap (lam p) a) (sub (one b) q) (i+1+occ0 q*j)

theorem Weight.rename {p q} (h : Weight p q n) (r : Nat → Nat) :
    Weight (ren r p) (ren r q) n := by
  induction h generalizing r with
  | var => exact .var _
  | app _ _ f a => exact .app (f _) (a _)
  | abs _ b => exact .abs (b _)
  | beta _ _ b a =>
    have w := Weight.beta (b (up r)) (a r)
    rw [occRen,betaRen] at w
    exact w

theorem Weight.ofPar {p q} (h : Par p q) : ∃ n, Weight p q n := by
  induction h with
  | var => exact ⟨_,.var _⟩
  | app _ _ f a =>
    obtain ⟨_,l⟩ := f
    obtain ⟨_,r⟩ := a
    exact ⟨_,.app l r⟩
  | abs _ b => obtain ⟨_,l⟩ := b; exact ⟨_,.abs l⟩
  | beta _ _ f a =>
    obtain ⟨_,l⟩ := f
    obtain ⟨_,r⟩ := a
    exact ⟨_,.beta l r⟩

theorem Weight.lift {s t : Env} {k : Nat → Nat} (e : ∀ i, Weight (s i) (t i) (k i)) :
    ∀ i, Weight (ext s i) (ext t i) (pushCost 0 k i) := by
  intro i
  cases i with
  | zero => exact .var _
  | succ i => exact (e i).rename _

theorem Weight.castCost {p q i j} (h : Weight p q i) (e : i = j) : Weight p q j := e ▸ h

theorem Weight.inst {p q} (h : Weight p q n) {s t : Env} {k : Nat → Nat}
    (e : ∀ i, Weight (s i) (t i) (k i)) :
    Weight (sub s p) (sub t q) (n + cost k q) := by
  induction h generalizing s t k with
  | var i => simpa only [cost,Nat.zero_add,sub] using e i
  | app _ _ f a =>
    simpa only [cost,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,sub] using
      (Weight.app (f e) (a e))
  | abs _ b => exact .abs (b (Weight.lift e))
  | beta _ _ b a =>
    have w := Weight.beta (b (Weight.lift e)) (a e)
    rw [occSub,betaSub,Nat.mul_add] at w
    rw [costOne,sub,sub]
    exact w.castCost (by omega)

end FrontierResearch.HeadEval
