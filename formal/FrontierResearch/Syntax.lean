namespace FrontierResearch

inductive T where
  | v (i : Nat)
  | ap (f a : T)
  | lam (b : T)
  deriving DecidableEq, Repr
open T

def up (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

@[simp] def ren (r : Nat → Nat) : T → T
  | v i => v (r i)
  | ap f a => ap (ren r f) (ren r a)
  | lam b => lam (ren (up r) b)

abbrev Env := Nat → T
def ext (s : Env) : Env
  | 0 => v 0
  | i+1 => ren Nat.succ (s i)

@[simp] def sub (s : Env) : T → T
  | v i => s i
  | ap f a => ap (sub s f) (sub s a)
  | lam b => lam (sub (ext s) b)

def one (a : T) : Env
  | 0 => a
  | i+1 => v i

@[simp] def Scope (n : Nat) : T → Prop
  | v i => i < n
  | ap f a => Scope n f ∧ Scope n a
  | lam b => Scope (n+1) b

abbrev Closed := Scope 0

theorem renRen (t : T) (r q : Nat → Nat) :
    ren r (ren q t) = ren (fun i => r (q i)) t := by
  induction t generalizing r q with
  | v => rfl
  | ap _ _ f a => simp [f,a]
  | lam _ ih =>
    simp only [ren,ih]
    congr 2
    funext i
    cases i <;> rfl

theorem subRen (t : T) (s : Env) (r : Nat → Nat) :
    sub s (ren r t) = sub (fun i => s (r i)) t := by
  induction t generalizing s r with
  | v => rfl
  | ap _ _ f a => simp [f,a]
  | lam _ ih =>
    simp only [ren,sub,ih]
    congr 2
    funext i
    cases i <;> rfl

theorem renSub (t : T) (r : Nat → Nat) (s : Env) :
    ren r (sub s t) = sub (fun i => ren r (s i)) t := by
  induction t generalizing r s with
  | v => rfl
  | ap _ _ f a => simp [f,a]
  | lam _ ih =>
    simp only [ren,sub,ih]
    congr 2
    funext i
    cases i <;> simp [ext,renRen,up]

theorem subSub (t : T) (s q : Env) :
    sub s (sub q t) = sub (fun i => sub s (q i)) t := by
  induction t generalizing s q with
  | v => rfl
  | ap _ _ f a => simp [f,a]
  | lam _ ih =>
    simp only [sub,ih]
    congr 2
    funext i
    cases i <;> simp [ext,subRen,renSub]

@[simp] theorem subId (t : T) : sub v t = t := by
  have e : ext v = v := by funext i; cases i <;> rfl
  induction t <;> simp_all

theorem betaSub (b a : T) (s : Env) :
    sub (one (sub s a)) (sub (ext s) b) = sub s (sub (one a) b) := by
  rw [subSub,subSub]
  congr 1
  funext i
  cases i <;> simp [ext,one,subRen]

theorem betaRen (b a : T) (r : Nat → Nat) :
    sub (one (ren r a)) (ren (up r) b) = ren r (sub (one a) b) := by
  rw [subRen,renSub]
  congr 1
  funext i
  cases i <;> rfl

theorem agree {n t} (h : Scope n t) {s q : Env}
    (e : ∀ i, i < n → s i = q i) : sub s t = sub q t := by
  induction t generalizing n s q with
  | v i => exact e i h
  | ap _ _ f a => simp [f h.1 e, a h.2 e]
  | lam _ ih =>
    apply congrArg lam
    apply ih h
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simp [ext,e i (by omega)]

theorem fixed {t} (h : Closed t) (s : Env) : sub s t = t :=
  (agree h (q := v) (by intros; omega)).trans (subId t)

theorem fixedRen {t} (h : Closed t) (r : Nat → Nat) : ren r t = t := by
  simpa using (renSub t r v).trans (fixed h _)

end FrontierResearch
