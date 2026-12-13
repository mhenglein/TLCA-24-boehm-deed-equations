/-!
# TLCA 24 · What a set of closed deed solutions forgets

Short verification route

With Lean 4.33.1 run lean A003Guard.lean. This file has no project imports.
The last theorem, binaryDeedSeparation, has no assumptions. Its proposition
BinarySeparation is printed along with its logical dependencies.

The three terms are closed and in beta normal form, with exactly two initial
lambdas. Their equations share a left side. All valid marker pairs give
identical nonempty sets of closed deed solutions. One original equation has
precisely the identity class as solutions. The other has no solution.

Read the statement first, then binaryFromProbe. The key case split concerns
the second input B. If B reduces to a lambda, it is beta equal to λu.B u
for fresh u. Otherwise equality of B A U and B I V forces equality of the
respective arguments. Enumeration and the probe construction supply the
remaining ingredient. The proof uses beta only, including under binders.

The proof extracts the relevant definitions and lemmas from the TLCA 24
repository at the following revisions. See A003Guard.md for the paper proof.
Source modules  9231803f77e9f8820c98323706ac4f8203d85102
Binary argument 589093759b2c1e9941df42578d42614ccc752720
-/

/-
MIT License

Copyright (c) 2026 Marcus Henglein

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-! ## 1. Terms, substitution and beta equality

Variables are de Bruijn indices. Theorem beta_iff connects the common-reduct
definition of equality to the least congruence containing beta. -/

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

namespace FrontierResearch
open T

/-- One round of parallel beta reduction, including an idle round. -/
inductive Par : T → T → Prop where
  | var (i) : Par (v i) (v i)
  | app : Par f g → Par a b → Par (ap f a) (ap g b)
  | abs : Par a b → Par (lam a) (lam b)
  | beta : Par p q → Par a b → Par (ap (lam p) a) (sub (one b) q)

theorem idle (t) : Par t t := by
  induction t <;> constructor <;> assumption

theorem Par.rename {p q} (h : Par p q) (r) : Par (ren r p) (ren r q) := by
  induction h generalizing r with
  | var => constructor
  | app _ _ f a => exact .app (f _) (a _)
  | abs _ b => exact .abs (b _)
  | beta _ _ b a => rw [← betaRen]; exact .beta (b _) (a _)

theorem Par.inst {p q} (h : Par p q) {s u : Env} (e : ∀ i, Par (s i) (u i)) :
    Par (sub s p) (sub u q) := by
  have lift : ∀ {s u : Env}, (∀ i, Par (s i) (u i)) → ∀ i, Par (ext s i) (ext u i) := by
    intro s u h i
    cases i with
    | zero => exact .var 0
    | succ i => exact (h i).rename _
  induction h generalizing s u with
  | var i => exact e i
  | app _ _ f a => exact .app (f e) (a e)
  | abs _ b => exact .abs (b (lift e))
  | beta _ _ b a => rw [← betaSub]; exact .beta (b (lift e)) (a e)

def dev : T → T
  | v i => v i
  | lam p => lam (dev p)
  | ap (lam b) a => sub (one (dev a)) (dev b)
  | ap f a => ap (dev f) (dev a)

theorem triangle {p q} (h : Par p q) : Par q (dev p) := by
  induction h with
  | var i => exact .var i
  | abs _ b => exact .abs b
  | @app f g a b h _ ih ia =>
    cases f with
    | v | ap => exact .app ih ia
    | lam p =>
      cases h
      cases ih with
      | abs j => exact .beta j ia
  | beta _ _ ih ia =>
    apply ih.inst
    intro i
    cases i with
    | zero => exact ia
    | succ i => exact .var i

inductive Run : Nat → T → T → Prop where
  | nil : Run 0 p p
  | step : Par p q → Run n q r → Run (n+1) p r

theorem strip {p q r n} (h : Par p q) (j : Run n p r) :
    ∃ t, Run n q t ∧ Par r t := by
  induction j generalizing q with
  | nil => exact ⟨_, .nil,h⟩
  | step a _ ih =>
    obtain ⟨_,b,c⟩ := ih (triangle a)
    exact ⟨_,.step (triangle h) b,c⟩

theorem grid {p q r n m} (h : Run m p q) (j : Run n p r) :
    ∃ t, Run n q t ∧ Run m r t := by
  induction h generalizing r with
  | nil => exact ⟨_,j,.nil⟩
  | step a _ ih =>
    obtain ⟨_,b,c⟩ := strip a j
    obtain ⟨_,d,e⟩ := ih b
    exact ⟨_,d,.step c e⟩

theorem Run.cat {p q r n m} (h : Run m p q) (j : Run n q r) : Run (n+m) p r := by
  induction h with
  | nil => exact j
  | step a _ ih => exact .step a (ih j)

theorem Run.map {p q n} (h : Run n p q) (f : T → T)
    (e : ∀ {a b}, Par a b → Par (f a) (f b)) : Run n (f p) (f q) := by
  induction h with
  | nil => exact .nil
  | step a _ ih => exact .step (e a) ih

theorem Run.inst {p q n} (h : Run n p q) (s : Env) : Run n (sub s p) (sub s q) :=
  h.map _ fun a => a.inst (fun _ => idle _)

def Join (m n : Nat) (p q : T) := ∃ t, Run m p t ∧ Run n q t
def Conv (p q : T) := ∃ m n, Join m n p q
infix:50 " ≈β " => Conv

theorem Conv.refl (p) : p ≈β p := ⟨0,0,p,.nil,.nil⟩
theorem Run.conv {n p q} (h : Run n p q) : p ≈β q := ⟨n,0,_,h,.nil⟩
theorem Par.conv {p q} (h : Par p q) : p ≈β q := (Run.step h .nil).conv
theorem Conv.symm {p q} : p ≈β q → q ≈β p
  | ⟨_,_,_,h,j⟩ => ⟨_,_,_,j,h⟩
theorem Conv.trans {p q r} (h : p ≈β q) (j : q ≈β r) : p ≈β r := by
  obtain ⟨_,_,_,a,b⟩ := h
  obtain ⟨_,_,_,c,d⟩ := j
  obtain ⟨_,e,f⟩ := grid b c
  exact ⟨_,_,_,a.cat e,d.cat f⟩

theorem Conv.map {p q} (h : p ≈β q) (f : T → T)
    (e : ∀ {a b}, Par a b → Par (f a) (f b)) : f p ≈β f q := by
  obtain ⟨_,_,_,a,b⟩ := h
  exact ⟨_,_,_,a.map f e,b.map f e⟩

theorem Conv.app {p q a b} (h : p ≈β q) (j : a ≈β b) : ap p a ≈β ap q b :=
  (h.map (ap · a) (fun k => .app k (idle _))).trans
    (j.map (ap q) (fun k => .app (idle _) k))

theorem Conv.abs {p q} (h : p ≈β q) : lam p ≈β lam q := h.map lam Par.abs
theorem Conv.inst {p q} (h : p ≈β q) (s : Env) : sub s p ≈β sub s q :=
  h.map _ (fun k => k.inst (fun _ => idle _))

/-- The usual least congruence containing beta. -/
inductive EqBeta : T → T → Prop where
  | refl : EqBeta p p
  | symm : EqBeta p q → EqBeta q p
  | trans : EqBeta p q → EqBeta q r → EqBeta p r
  | app : EqBeta p q → EqBeta a b → EqBeta (ap p a) (ap q b)
  | abs : EqBeta p q → EqBeta (lam p) (lam q)
  | beta : EqBeta (ap (lam b) a) (sub (one a) b)

theorem beta_iff {p q} : EqBeta p q ↔ p ≈β q := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | symm _ ih => exact ih.symm
    | trans _ _ a b => exact a.trans b
    | app _ _ a b => exact a.app b
    | abs _ a => exact a.abs
    | beta => exact (Par.beta (idle _) (idle _)).conv
  · have par : ∀ {x y}, Par x y → EqBeta x y := by
      intro x y h
      induction h with
      | var => exact .refl
      | app _ _ a b => exact .app a b
      | abs _ a => exact .abs a
      | beta _ _ a b => exact .trans (.app (.abs a) b) .beta
    have run : ∀ {k x y}, Run k x y → EqBeta x y := by
      intro k x y h
      induction h with
      | nil => exact .refl
      | step a _ ih => exact .trans (par a) ih
    rintro ⟨_,_,_,h,j⟩
    exact .trans (run h) (.symm (run j))

end FrontierResearch

/-! ## 2. Codes, normalized deeds and the exact statement -/

namespace FrontierResearch
open T

/-- Index 0 denotes the innermost binder, hence the last argument. -/
@[simp] def wrap : Nat → T → T
  | 0, p => p
  | n+1,p => lam (wrap n p)

@[simp] def feed : Nat → T → Env → T
  | 0,f,_ => f
  | n+1,f,s => feed n (ap f (s n)) s

def push (t : T) (s : Env) : Env
  | 0 => t
  | i+1 => s i

@[simp] def fill : Nat → Env → Env → Env
  | 0,_,s => s
  | n+1,a,s => fill n a (push (a n) s)

theorem slot {i n} (h : i < n) (a s) : fill n a s i = a i := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases e : i < n
    · exact ih e _
    have d : ∀ j t, fill j a t j = t 0 := by
      have g : ∀ j t l, fill j a t (l+j) = t l := by
        intro j
        induction j with
        | zero => intros; rfl
        | succ j k =>
          intro t l
          rw [fill,show l+(j+1) = (l+1)+j by omega,k]; rfl
      intro j t
      simpa using g j t 0
    have : i = n := by omega
    subst i
    rw [fill,d]; rfl

theorem subFeed (n f a s) :
    sub s (feed n f a) = feed n (sub s f) (fun i => sub s (a i)) := by
  induction n generalizing f <;> simp_all

theorem feedEq {n f g} {a b : Env} (h : f ≈β g)
    (e : ∀ i, i < n → a i ≈β b i) : feed n f a ≈β feed n g b := by
  induction n generalizing f g with
  | zero => exact h
  | succ n ih => exact ih (h.app (e n (by omega))) (fun i hi => e i (by omega))

theorem plug (n p s a) :
    feed n (sub s (wrap n p)) a ≈β sub (fill n a s) p := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    have h := (Par.beta (idle (sub (ext s) (wrap n p))) (idle (a n))).conv
    rw [subSub] at h
    have e : (fun i => sub (one (a n)) (ext s i)) = push (a n) s := by
      funext i
      cases i <;> simp [one,ext,push,subRen]
    rw [e] at h
    exact (feedEq h (n:=n) (a:=a) (b:=a) (fun _ _ => .refl _)).trans (ih _)

theorem full (n p a) : feed n (wrap n p) a ≈β sub (fill n a v) p := by
  simpa using plug n p v a

def code (m : Nat) (c : Env) (f : T) : T :=
  lam (feed m (ren Nat.succ f) (fun i => ap (v 0) (ren Nat.succ (c i))))

theorem evalCode (m c f s) :
    ap (code m c f) s ≈β feed m f (fun i => ap s (c i)) := by
  unfold code
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [subFeed,sub,subRen,one,subId]
  exact .refl _

def Reads (m : Nat) (c : Env) (s : T) (a : Env) :=
  ∀ i, i < m → ap s (c i) ≈β a i

theorem readCode {m c s a} (h : Reads m c s a) (p) :
    ap (code m c (wrap m p)) s ≈β sub (fill m a v) p :=
  (evalCode ..).trans ((feedEq (.refl _) h).trans (full ..))

def markers (m : Nat) : Env := fun i => wrap m (v i)

theorem scopeRen {n m t} {r : Nat → Nat} (h : Scope n t)
    (e : ∀ i, i < n → r i < m) : Scope m (ren r t) := by
  induction t generalizing n m r with
  | v => exact e _ h
  | ap _ _ f a => exact ⟨f h.1 e,a h.2 e⟩
  | lam _ b =>
    apply b h
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (e i (by omega))

theorem scopeSub {n m t} {s : Env} (h : Scope n t)
    (e : ∀ i, i < n → Scope m (s i)) : Scope m (sub s t) := by
  induction t generalizing n m s with
  | v => exact e _ h
  | ap _ _ f a => exact ⟨f h.1 e,a h.2 e⟩
  | lam _ b =>
    apply b h
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact scopeRen (e i (by omega)) (fun _ h => Nat.succ_lt_succ h)

end FrontierResearch

namespace FrontierResearch
open T

def under : Nat → Env → Env
  | 0,s => s
  | n+1,s => ext (under n s)

theorem subWrap (n p s) : sub s (wrap n p) = wrap n (sub (under n s) p) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have e : ∀ s, under n (ext s) = ext (under n s) := by
      intro s
      clear ih
      induction n <;> simp_all [under]
    simp [ih,e,under]

def row (n : Nat) (x : T) := under n (one x)

theorem peelLam {n p q} (h : Run n (lam p) q) : ∃ t, q = lam t ∧ Run n p t := by
  induction n generalizing p with
  | zero => cases h; exact ⟨_,rfl,.nil⟩
  | succ _ ih =>
    cases h with
    | step a b =>
      cases a with
      | abs c =>
        obtain ⟨_,e,j⟩ := ih b
        exact ⟨_,e,.step c j⟩

theorem wrap_iff (n p q) : wrap n p ≈β wrap n q ↔ p ≈β q := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    constructor
    · rintro ⟨_,_,_,a,b⟩
      obtain ⟨_,rfl,c⟩ := peelLam a
      obtain ⟨_,e,d⟩ := peelLam b
      cases e
      exact ih.mp ⟨_,_,_,c,d⟩
    · exact fun h => (ih.mpr h).abs

def Solves (f g x : T) := ap f x ≈β ap g x

theorem changeSides {a b c d} (e : a ≈β c) (j : b ≈β d) :
    a ≈β b ↔ c ≈β d :=
  ⟨fun h => e.symm.trans (h.trans j),fun h => e.trans (h.trans j.symm)⟩

theorem residual (n p x) : ap (wrap (n+1) p) x ≈β wrap n (sub (row n x) p) := by
  rw [wrap, row, ← subWrap]
  exact (Par.beta (idle _) (idle _)).conv

theorem readBody {m c s a p} (hp : Scope m p) (h : Reads m c s a) :
    ap (code m c (wrap m p)) s ≈β sub a p := by
  have e := agree hp (s:=fill m a v) (q:=a) (fun _ hi => slot hi _ _)
  rw [← e]
  exact readCode h p

theorem scopeWrap (n m p) : Scope m (wrap n p) ↔ Scope (n+m) p := by
  induction n generalizing m with
  | zero => simp
  | succ n ih => simp [ih,Nat.succ_add,Nat.add_assoc]

theorem selectorClosed {i m} (hi : i < m) : Closed (markers m i) :=
  (scopeWrap ..).mpr hi

/-- All other slots may be arbitrary, even if s is open. -/
theorem necessary {n p q x s} {c : Env}
    (h : Solves (wrap (n+1) p) (wrap (n+1) q) x) (e : ap s (c n) ≈β x) :
    Solves (code (n+1) c (wrap (n+1) p)) (code (n+1) c (wrap (n+1) q)) s := by
  let a := fun i => ap s (c i)
  have j : ap (wrap (n+1) p) (a n) ≈β ap (wrap (n+1) q) (a n) :=
    ((Conv.refl _).app e).trans (Conv.trans h ((Conv.refl _).app e.symm))
  exact (evalCode ..).trans ((feedEq j (n:=n) (a:=a) (b:=a) (fun _ _ => .refl _)).trans
    (evalCode (n+1) c (wrap (n+1) q) s).symm)

end FrontierResearch

namespace FrontierResearch
open T

def Head (t : T) := ∀ b, t ≠ lam b

@[simp] def Normal : T → Prop
  | v _ => True
  | lam b => Normal b
  | ap f a => Head f ∧ Normal f ∧ Normal a

def Neutral (p : T) := Head p ∧ Normal p
def Input (m : Nat) (p : T) := Scope m p ∧ Neutral p
def Deed (d : T) := Closed d ∧ ∃ p, d = lam p ∧ Neutral p

@[simp] def EtaFree : T → Prop
  | v _ => True
  | ap f a => EtaFree f ∧ EtaFree a
  | lam b => EtaFree b ∧ ∀ f, b ≠ ap (ren Nat.succ f) (v 0)

structure Markers (m : Nat) (c : Env) : Prop where
  closed : ∀ i, i < m → Closed (c i)
  nf : ∀ i, i < m → Normal (c i)
  eta : ∀ i, i < m → EtaFree (c i)
  distinct : ∀ i j, i < m → j < m → c i = c j → i = j

theorem wrapInj {m p q} (e : wrap m p = wrap m q) : p = q := by
  induction m with
  | zero => exact e
  | succ _ ih => exact ih (lam.inj e)

theorem selectors (m) : Markers m (markers m) := by
  have nf : ∀ n i, Normal (wrap n (v i)) := by
    intro n i
    induction n <;> simp_all
  have et : ∀ n i, EtaFree (wrap n (v i)) := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [wrap,EtaFree]
      exact ⟨ih,by cases n <;> simp⟩
  exact ⟨fun _ h => selectorClosed h,fun i _ => nf m i,fun i _ => et m i,
    fun _ _ _ _ h => v.inj (wrapInj (m:=m) h)⟩

theorem still {p q} (h : Normal p) (j : Par p q) : q = p := by
  induction j with
  | var => rfl
  | abs _ ih => rw [ih h]
  | app _ _ f a => rw [f h.2.1,a h.2.2]
  | beta => exact (h.1 _ rfl).elim

theorem renHead {t} (h : Head t) (r) : Head (ren r t) := by
  cases t <;> simp_all [Head]

theorem renNormal {t} (h : Normal t) (r) : Normal (ren r t) := by
  induction t generalizing r with
  | v => trivial
  | lam _ b => exact b h _
  | ap _ _ f a => exact ⟨renHead h.1 _, f h.2.1 _, a h.2.2 _⟩

theorem liftN {s : Env} {n} (h : ∀ i, i < n → Neutral (s i)) :
    ∀ i, i < n+1 → Neutral (ext s i) := by
  intro i hi
  cases i with
  | zero => simp [ext,Neutral,Head]
  | succ i =>
    have g := h i (by omega)
    exact ⟨renHead g.1 _,renNormal g.2 _⟩

theorem subHead {t n} {s : Env} (h : Head t) (g : Scope n t)
    (e : ∀ i, i < n → Neutral (s i)) : Head (sub s t) := by
  cases t with
  | v i => exact (e i g).1
  | lam => exact (h _ rfl).elim
  | ap => simp [Head]

theorem subNormal {t n} {s : Env} (h : Normal t) (g : Scope n t)
    (e : ∀ i, i < n → Neutral (s i)) : Normal (sub s t) := by
  induction t generalizing n s with
  | v i => exact (e i g).2
  | lam _ b => exact b h g (liftN e)
  | ap _ _ f a => exact ⟨subHead h.1 g.1 e,f h.2.1 g.1 e,a h.2.2 g.2 e⟩

def tapped (c : Env) : Env := fun i => ap (v 0) (c i)
def normalized (c : Env) (p : T) := lam (sub (tapped c) p)

theorem normalize {m p c} (hp : Input m p) (hc : Markers m c) :
    code m c (wrap m p) ≈β normalized c p ∧ Deed (normalized c p) := by
  have h : Closed (wrap m p) := (scopeWrap ..).mpr hp.1
  have e : ∀ i, i < m → Neutral (tapped c i) := by
    intro i hi
    simp [Neutral,Head,tapped,hc.nf i hi]
  constructor
  · unfold code normalized
    rw [fixedRen h]
    apply Conv.abs
    have j := feedEq (Conv.refl (wrap m p)) (n:=m)
      (a:=fun i => ap (v 0) (ren Nat.succ (c i))) (b:=tapped c)
      (fun i hi => by rw [fixedRen (hc.closed i hi)]; exact .refl _)
    rw [← agree hp.1 (s:=fill m (tapped c) v) (q:=tapped c) (fun _ hi => slot hi _ _)]
    exact j.trans (full ..)
  · refine ⟨?_,_,rfl,subHead hp.2.1 hp.1 e,subNormal hp.2.2 hp.1 e⟩
    apply scopeSub hp.1
    intro i hi
    have g := hc.closed i hi
    refine ⟨Nat.zero_lt_succ _, ?_⟩
    simpa [fixedRen g] using (scopeRen (r:=id) g (m:=1) (by intros; omega))

end FrontierResearch

namespace FrontierResearch
open T

def ident := lam (v 0)
def konst := lam (lam (v 1))
def second := lam (lam (v 0))

def constI := lam ident

end FrontierResearch

open FrontierResearch FrontierResearch.T
namespace ProtectedArgument

/-- The same three normal inputs work for all binary marker families.
    The closed solutions of the two deed equations coincide and contain
    λz.I. One original equation has exactly the β-class of I as solutions.
    The other has none, even allowing open terms. -/
def BinarySeparation : Prop :=
    ∃ l r t, Input 2 l ∧ Input 2 r ∧ Input 2 t ∧
      (∀ c, Markers 2 c →
        Deed (normalized c l) ∧ Deed (normalized c r) ∧ Deed (normalized c t) ∧
        Closed constI ∧ Solves (normalized c l) (normalized c r) constI ∧
        ∀ s, Closed s →
          (Solves (normalized c l) (normalized c r) s ↔
           Solves (normalized c l) (normalized c t) s)) ∧
      Closed ident ∧ Solves (wrap 2 l) (wrap 2 r) ident ∧
      (∀ x, Solves (wrap 2 l) (wrap 2 r) x ↔ x ≈β ident) ∧
      (∀ x, ¬ Solves (wrap 2 l) (wrap 2 t) x)

end ProtectedArgument

/-! ## 3. From an eta-sensitive probe to two equations

The probe is a closed H such that H B equals H (λu.B u) for each closed B,
yet this equality fails when B is a variable. The proof below uses this
property before constructing its witness in the remaining sections. -/

namespace ProtectedArgument

def eta (b : T) := lam (ap (ren Nat.succ b) (v 0))

/-! ## The second argument controls cancellation -/

/-- No reduct exposes a lambda at the root. -/
def Blocked (b : T) := ∀ {n t}, Run n b t → Head t

theorem renConv {p q} (h : p ≈β q) (r) : ren r p ≈β ren r q :=
  h.map _ (fun j => j.rename r)

theorem splitHead (b : T) : Blocked b ∨ b ≈β eta b := by
  by_cases h : b ≈β eta b
  · exact .inr h
  left
  intro n t path u eq
  subst t
  have retract : eta (lam u) ≈β lam u := by
    have j := (Par.beta (idle (ren (up Nat.succ) u)) (idle (v 0))).conv
    have e : (fun i => one (v 0) (up Nat.succ i)) = v := by
      funext i
      cases i <;> rfl
    rw [subRen, e, subId] at j
    exact j.abs
  have k : eta b ≈β eta (lam u) :=
    ((renConv path.conv Nat.succ).app (.refl _)).abs
  exact h (path.conv.trans (k.trans retract).symm)

theorem peelBlocked {f a t n} (h : Blocked f) (r : Run n (ap f a) t) :
    ∃ g u, t = ap g u ∧ Run n f g ∧ Run n a u := by
  induction n generalizing f a with
  | zero => cases r; exact ⟨_,_,rfl,.nil,.nil⟩
  | succ n ih =>
    cases r with
    | step p q =>
      cases p with
      | beta => exact (h .nil _ rfl).elim
      | app l k =>
        obtain ⟨_,_,e,c,d⟩ := ih (fun j => h (.step l j)) q
        exact ⟨_,_,e,.step l c,.step k d⟩

theorem blockedApp {f} (h : Blocked f) (x) : Blocked (ap f x) := by
  intro n t j
  obtain ⟨_,_,rfl,_⟩ := peelBlocked h j
  intro y k
  contradiction

theorem cancel {f g a b} (hf : Blocked f) (hg : Blocked g) (e : ap f a ≈β ap g b) :
    f ≈β g ∧ a ≈β b := by
  obtain ⟨_,_,_,l,r⟩ := e
  obtain ⟨_,_,rfl,p,q⟩ := peelBlocked hf l
  obtain ⟨_,_,eq,r,s⟩ := peelBlocked hg r
  cases eq
  exact ⟨⟨_,_,_,p,r⟩,⟨_,_,_,q,s⟩⟩

theorem cancelTwo {f a b u v} (hf : Blocked f)
    (e : ap (ap f a) u ≈β ap (ap f b) v) : a ≈β b ∧ u ≈β v := by
  obtain ⟨h,k⟩ := cancel (blockedApp hf a) (blockedApp hf b) e
  exact ⟨(cancel hf hf h).2,k⟩

/-! ## Hide arbitrary computations in a normal form -/

/-- Insert variable d as the operator of every application.
    When d is assigned I this restores the original computation. -/
def prefixI (d : Nat) : T → T
  | v i => v i
  | lam body => lam (prefixI (d+1) body)
  | ap f x => ap (ap (v d) (prefixI d f)) (prefixI d x)

theorem prefixNormal (p d) : Normal (prefixI d p) := by
  induction p generalizing d <;> simp_all [prefixI,Head]

theorem prefixScope {p d} (h : Scope d p) : Scope (d+1) (prefixI d p) := by
  induction p generalizing d with
  | v i => exact Nat.lt_succ_of_lt h
  | lam _ ih => exact ih h
  | ap _ _ f a => exact ⟨⟨Nat.lt_succ_self _, f h.1⟩,a h.2⟩

theorem restore {s : Env} {d} (p) (e : s d ≈β ident) :
    sub s (prefixI d p) ≈β sub s p := by
  induction p generalizing d s with
  | v => exact .refl _
  | lam _ ih => exact (ih (d:=d+1) (s:=ext s) (renConv e Nat.succ)).abs
  | ap _ _ f a =>
    have r := (e.app (f e)).trans (Par.beta (idle (v 0)) (idle _)).conv
    exact r.app (a e)

def payload (p z : T) := ap (ap (v 1) (prefixI 1 p)) z
def guard (a u : T) := ap (ap (v 0) a) u
def lhs (p : T) := guard (v 1) (payload p (v 0))
def rhs (p : T) := guard ident (payload p (v 0))
def alt (p : T) := guard ident (payload p (eta (v 0)))

theorem valid {p} (cp : Closed p) :
    Input 2 (lhs p) ∧ Input 2 (rhs p) ∧ Input 2 (alt p) := by
  have sc : Scope 1 p := by
    simpa [fixedRen cp] using (scopeRen (r:=id) cp (m:=1) (by intros; omega))
  have a := prefixScope sc
  have b := prefixNormal p 1
  simp [lhs,rhs,alt,guard,payload,Input,Neutral,Head,eta,ident,a,b]

theorem evalPayload {p} {s : Env} (cp : Closed p) (e : s 1 ≈β ident) (z) :
    sub s (payload p z) ≈β ap p (sub s z) := by
  have r := (e.app (restore p e)).trans (Par.beta (idle (v 0)) (idle _)).conv
  rw [sub, one, fixed cp] at r
  exact r.app (.refl _)

/-- Once the second slot is closed, the two predicates agree for every
    first slot. The first slot is not even required to be closed. -/
theorem agreeAll {p} (cp : Closed p)
    (same : ∀ z, Closed z → ap p z ≈β ap p (eta z)) {s : Env} (cb : Closed (s 0)) :
    sub s (lhs p) ≈β sub s (rhs p) ↔ sub s (lhs p) ≈β sub s (alt p) := by
  rcases splitHead (s 0) with h|h
  · have eq (e : s 1 ≈β ident) :
        sub s (payload p (v 0)) ≈β sub s (payload p (eta (v 0))) := by
      exact (evalPayload cp e (v 0)).trans
        ((same (s 0) cb).trans (evalPayload cp e (eta (v 0))).symm)
    constructor
    · intro k
      have e : s 1 ≈β ident := (cancelTwo h k).1
      exact ((Conv.refl (s 0)).app e).app (eq e)
    · intro k
      have e : s 1 ≈β ident := (cancelTwo h k).1
      exact ((Conv.refl (s 0)).app e).app (.refl _)
  · have q : sub s (rhs p) ≈β sub s (alt p) :=
      (Conv.refl _).app ((Conv.refl _).app h)
    exact changeSides (.refl _) q

theorem blockedVariable (i) : Blocked (v i) := by
  intro n t j
  have a : ∀ {k u}, Run k (v i) u → u = v i := by
    intro k
    induction k with
    | zero => intro u r; cases r; rfl
    | succ k ih =>
      intro u r
      cases r with
      | step f g => cases f; exact ih g
  rw [a j]
  simp [Head]

/-- In the original equations b is free after stripping the one shared
    lambda. Cancellation forces x to be I. The second equation then fails
    the protected probe. The argument even allows open x. -/
theorem originalRows {p} (cp : Closed p) (diff : ¬ ap p (v 0) ≈β ap p (eta (v 0))) (x) :
    (Solves (wrap 2 (lhs p)) (wrap 2 (rhs p)) x ↔ x ≈β ident) ∧
    ¬ Solves (wrap 2 (lhs p)) (wrap 2 (alt p)) x := by
  have reg (q : T) : Solves (wrap 2 (lhs p)) (wrap 2 q) x ↔
      sub (row 1 x) (lhs p) ≈β sub (row 1 x) q :=
    (changeSides (residual 1 _ _) (residual 1 _ _)).trans (wrap_iff 1 _ _)
  rw [reg,reg]
  have hb : Blocked (row 1 x 0) := blockedVariable 0
  refine ⟨⟨?_,?_⟩, ?_⟩
  · intro h
    have eq : ren Nat.succ x ≈β ident := (cancelTwo hb h).1
    have j := eq.inst (one ident)
    rw [subRen, show (fun i => one ident (Nat.succ i)) = v by rfl, subId] at j
    exact j
  · intro e
    exact ((Conv.refl (v 0)).app (renConv e Nat.succ)).app (.refl _)
  · intro h
    obtain ⟨e,j⟩ := cancelTwo hb h
    exact diff ((evalPayload cp (s:=row 1 x) e (v 0)).symm.trans
      (j.trans (evalPayload cp e (eta (v 0)))))

/-- All marker families of arity two work. No decoding assumption is needed.
    Apply both equations to the same S and inspect its second output. -/
theorem agreeEncoded {p} (cp : Closed p)
    (same : ∀ z, Closed z → ap p z ≈β ap p (eta z))
    {c : Env} (hc : Markers 2 c) {s} (cs : Closed s) :
    Solves (code 2 c (wrap 2 (lhs p))) (code 2 c (wrap 2 (rhs p))) s ↔
    Solves (code 2 c (wrap 2 (lhs p))) (code 2 c (wrap 2 (alt p))) s := by
  let a : Env := fun i => ap s (c i)
  have reads : Reads 2 c s a := fun _ _ => .refl _
  have h : Closed (a 0) := ⟨cs, hc.closed 0 (by decide)⟩
  obtain ⟨l,r,t⟩ := valid cp
  exact (changeSides (readBody l.1 reads) (readBody r.1 reads)).trans
    ((agreeAll cp same (s:=a) h).trans
      (changeSides (readBody l.1 reads) (readBody t.1 reads)).symm)

/-- The normal deeds from C002 have the same solutions as the raw code. -/
theorem normalizedIff {t u c} (ht : Input 2 t) (hu : Input 2 u)
    (hc : Markers 2 c) (s) :
    Solves (normalized c t) (normalized c u) s ↔
    Solves (code 2 c (wrap 2 t)) (code 2 c (wrap 2 u)) s :=
  (changeSides ((normalize ht hc).1.app (.refl _)) ((normalize hu hc).1.app (.refl _))).symm

/-- This is exactly the interface provided by an eta-sensitive probe.
    The probe itself can be constructed independently. -/
theorem binaryFromProbe {p} (cp : Closed p)
    (same : ∀ z, Closed z → ap p z ≈β ap p (eta z))
    (diff : ¬ ap p (v 0) ≈β ap p (eta (v 0))) : BinarySeparation := by
  obtain ⟨a,b,d⟩ := valid cp
  have h := originalRows cp diff
  have hit := (h ident).1.mpr (.refl _)
  refine ⟨lhs p,rhs p,alt p,a,b,d,?_,Nat.zero_lt_one,hit,fun x => (h x).1,fun x => (h x).2⟩
  intro c hc
  refine ⟨(normalize a hc).2,(normalize b hc).2,(normalize d hc).2,
    (by simp [Closed,constI,ident]),?_,?_⟩
  · apply (normalizedIff a b hc constI).mpr
    exact necessary (n:=1) (c:=c) hit (Par.beta (idle ident) (idle _)).conv
  · intro s cs
    exact (normalizedIff a b hc s).trans
      ((agreeEncoded cp same hc cs).trans (normalizedIff a d hc s).symm)

end ProtectedArgument

/-! ## 4. Enumerate all closed terms up to beta equality

Bracket abstraction reduces the problem to a finite basis. The queue
reaches all applicative expressions without evaluating their results. -/

/-! Bracket abstraction, preserving beta equality without an eta rule. -/
namespace FrontierResearch.Basis
open T
local infixl:72 " ⬝ " => T.ap

def combS := lam (lam (lam (v 2 ⬝ v 0 ⬝ (v 1 ⬝ v 0))))

inductive Built : Nat → T → Prop where
  | var : i < n → Built n (v i)
  | app : Built n f → Built n a → Built n (ap f a)
  | I : Built n ident
  | K : Built n konst
  | S : Built n combS

theorem constant (a) : konst ⬝ a ≈β lam (ren Nat.succ a) :=
  (Par.beta (idle _) (idle _)).conv

theorem abstractApp (p q) : combS ⬝ lam p ⬝ lam q ≈β lam (p ⬝ q) := by
  have e (t : T) : ren Nat.succ (lam t) ⬝ v 0 ≈β t := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [subRen]
    have eq : (fun i => one (v 0) (up Nat.succ i)) = v := by
      funext i; cases i <;> rfl
    rw [eq,subId]
    exact .refl _
  have j := full 2 (lam (v 2 ⬝ v 0 ⬝ (v 1 ⬝ v 0))) (push (lam q) (one (lam p)))
  exact j.trans ((e p).app (e q)).abs

theorem abstractBuilt {n p} (h : Built (n+1) p) :
    ∃ q, Built n q ∧ q ≈β lam p := by
  have k {u} (e : Built n u) (g : Closed u) :
      ∃ q, Built n q ∧ q ≈β lam u := by
    have j := constant u
    rw [fixedRen g] at j
    exact ⟨_,.app .K e,j⟩
  generalize d : n+1 = m at h
  induction h with
  | @var i _ hi =>
    cases i with
    | zero => exact ⟨_,.I,.refl _⟩
    | succ i => exact ⟨_,.app .K (.var (i:=i) (by omega)),constant (v i)⟩
  | app _ _ f a =>
    obtain ⟨_,u,j⟩ := f d
    obtain ⟨_,w,l⟩ := a d
    exact ⟨_,.app (.app .S u) w,(((Conv.refl _).app j).app l).trans (abstractApp ..)⟩
  | I => exact k .I (by simp [Closed,ident])
  | K => exact k .K (by simp [Closed,konst])
  | S => exact k .S (by simp [Closed,combS])

theorem complete {n p} (h : Scope n p) : ∃ q, Built n q ∧ q ≈β p := by
  induction p generalizing n with
  | v => exact ⟨_,.var h,.refl _⟩
  | ap _ _ f a =>
    obtain ⟨_,u,j⟩ := f h.1
    obtain ⟨_,w,l⟩ := a h.2
    exact ⟨_,.app u w,j.app l⟩
  | lam _ ih =>
    obtain ⟨_,u,j⟩ := ih h
    obtain ⟨_,w,l⟩ := abstractBuilt u
    exact ⟨_,w,l.trans j.abs⟩

end FrontierResearch.Basis

/-!
A stream of all closed terms up to beta conversion. The two lists are
levels of a breadth-first traversal of postfix stack programs. Neither
the traversal nor its completeness proof evaluates a generated program.
-/
namespace FrontierResearch.Programs
open T Basis
local infixl:72 " ⬝ " => T.ap

/-- Scott list constructors. A nonempty list also serves as a pair. -/
def node := lam (lam (lam (lam (v 0 ⬝ v 3 ⬝ v 2))))
def put (x y) := node ⬝ x ⬝ y
def fst (p) := p ⬝ ident ⬝ konst
def snd (p) := p ⬝ ident ⬝ second
def joinTop (s) := put (fst s ⬝ fst (snd s)) (snd (snd s))
def store (s back) :=
  put (put ident s) (put (put konst s) (put (put combS s) (put (joinTop s) back)))

def stepper :=
  lam (fst (v 0) ⬝ put (snd (v 0)) konst ⬝
    lam (lam (put (v 0) (store (v 1) (snd (v 2))))))
def output := lam (fst (fst (fst (v 0))))
def pack : List T → T
  | [] => konst
  | x :: xs => put x (pack xs)
def queue (f b) := put (pack f) (pack b)
def seed := queue [konst] []

theorem nodeRule (x y u g) : put x y ⬝ u ⬝ g ≈β g ⬝ x ⬝ y :=
  full 4 (v 0 ⬝ v 3 ⬝ v 2) (push g (push u (push y (one x))))

theorem left (x y) : fst (put x y) ≈β x :=
  (nodeRule ..).trans (full 2 (v 1) (push y (one x)))

theorem right (x y) : snd (put x y) ≈β y :=
  (nodeRule ..).trans (full 2 (v 0) (push y (one x)))

theorem fstCongr {x y} (h : x ≈β y) : fst x ≈β fst y :=
  (h.app (.refl _)).app (.refl _)
theorem sndCongr {x y} (h : x ≈β y) : snd x ≈β snd y :=
  (h.app (.refl _)).app (.refl _)
theorem putCongr {x y u w} (e : x ≈β y) (j : u ≈β w) : put x u ≈β put y w :=
  ((Conv.refl _).app e).app j
theorem storeCongr {u w} (s) (j : u ≈β w) : store s u ≈β store s w :=
  putCongr (.refl _) (putCongr (.refl _) (putCongr (.refl _) (putCongr (.refl _) j)))

theorem subPut (σ x y) : sub σ (put x y) = put (sub σ x) (sub σ y) := rfl
theorem subStore (σ x b) : sub σ (store x b) = store (sub σ x) (sub σ b) := rfl
theorem subFst (σ x) : sub σ (fst x) = fst (sub σ x) := rfl
theorem subSnd (σ x) : sub σ (snd x) = snd (sub σ x) := rfl

def handler (q) :=
  lam (lam (put (v 0) (store (v 1) (snd (ren Nat.succ (ren Nat.succ q))))))

theorem stepRule (f b) : stepper ⬝ put f b ≈β
    f ⬝ put (snd (put f b)) konst ⬝ handler (put f b) := by
  unfold stepper
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  exact ((left f b).app (.refl _)).app (.refl _)

theorem swap (b) : stepper ⬝ queue [] b ≈β queue b [] := by
  apply Conv.trans (stepRule _ _)
  apply Conv.trans (full 2 (v 1) (push (handler (queue [] b)) (one (put (snd (queue [] b)) konst))))
  exact putCongr (right ..) (.refl _)

theorem handle (q x y) : handler q ⬝ x ⬝ y ≈β put y (store x (snd q)) := by
  have h := full 2 (put (v 0) (store (v 1) (snd (ren Nat.succ (ren Nat.succ q))))) (push y (one x))
  rw [subPut,subStore,subSnd,subRen,subRen] at h
  have e : (fun i => fill 2 (push y (one x)) v (i.succ.succ)) = v := rfl
  rw [e,subId] at h
  exact h

def children (x : T) := [put ident x,put konst x,put combS x,joinTop x]

theorem process (x xs b) :
    stepper ⬝ queue (x::xs) b ≈β queue xs (children x ++ b) := by
  apply Conv.trans (stepRule (put x (pack xs)) (pack b))
  apply Conv.trans (nodeRule ..)
  apply Conv.trans (handle ..)
  exact putCongr (.refl _) (storeCongr x (right ..))

def Reach (q : T) := ∃ k, Nat.repeat (ap stepper) k seed ≈β q
def Visit (x : T) := ∃ xs b, Reach (queue (x :: xs) b)

theorem advance {q w} (h : Reach q) (j : stepper ⬝ q ≈β w) : Reach w := by
  obtain ⟨k,e⟩ := h
  exact ⟨k+1, ((Conv.refl stepper).app e).trans j⟩

theorem serve {s xs b} (h : Reach (queue xs b)) (m : s ∈ xs) : Visit s := by
  induction xs generalizing b with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp m with rfl|j
    · exact ⟨_,_,h⟩
    · exact ih (advance h (process ..)) j

theorem later {s xs b} (h : Reach (queue xs b)) (m : s ∈ b) : Visit s := by
  induction xs generalizing b with
  | nil => exact serve (advance h (swap b)) m
  | cons x xs ih =>
    exact ih (advance h (process ..)) (List.mem_append_right _ m)

theorem child {s t} (h : Visit s) (e : t ∈ children s) : Visit t := by
  obtain ⟨xs,b,j⟩ := h
  exact later (advance j (process ..)) (List.mem_append_left _ e)

def OnStack (s : T) := ∃ x, Visit x ∧ x ≈β s

theorem literal {s c} (j : OnStack s) (h : ∀ x, put c x ∈ children x) :
    OnStack (put c s) := by
  obtain ⟨_,v,e⟩ := j
  exact ⟨_,child v (h _),putCongr (.refl _) e⟩

theorem combine {f a s} (j : OnStack (put f (put a s))) : OnStack (put (ap f a) s) := by
  obtain ⟨x,v,e⟩ := j
  have t := (sndCongr e).trans (right ..)
  exact ⟨joinTop x,child v (by simp [children]),
    putCongr (((fstCongr e).trans (left ..)).app ((fstCongr t).trans (left ..)))
      ((sndCongr t).trans (right ..))⟩

theorem generate {p} (h : Built 0 p) {s} (j : OnStack s) : OnStack (put p s) := by
  generalize g : 0 = n at h
  induction h generalizing s with
  | var i => omega
  | app _ _ f a => exact combine (f (a j g) g)
  | I | K | S => exact literal j (by intro; simp [children])

theorem emit {p} (h : OnStack (put p konst)) :
    ∃ k, output ⬝ Nat.repeat (ap stepper) k seed ≈β p := by
  obtain ⟨x,⟨xs,b,k,e⟩,j⟩ := h
  refine ⟨k,?_⟩
  unfold output
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  have l : fst (Nat.repeat (ap stepper) k seed) ≈β pack (x::xs) :=
    (fstCongr e).trans (left ..)
  exact (fstCongr (((fstCongr l).trans (left ..)).trans j)).trans (left ..)

theorem enumeration :
    ∃ seed next out : T, Closed seed ∧ Closed next ∧ Closed out ∧
      ∀ b, Closed b → ∃ n, out ⬝ Nat.repeat (ap next) n seed ≈β b := by
  refine ⟨seed,stepper,output,?_,?_,?_,?_⟩
  · simp [Closed,seed,queue,pack,put,node,konst]
  · simp [Closed,stepper,fst,snd,put,store,node,joinTop,ident,konst,second,combS]
  · simp [Closed,output,fst,ident,konst]
  · intro b h
    obtain ⟨p,hp,e⟩ := complete h
    have start : OnStack konst := ⟨_,⟨[],[],0,.refl seed⟩,.refl _⟩
    obtain ⟨k,w⟩ := emit (generate hp start)
    exact ⟨k,w.trans e⟩

end FrontierResearch.Programs

/-! ## 5. Keep the free variable visible in every reduction -/

namespace FrontierResearch
open T

def delta := lam (ap (v 0) (v 0))
def loop := ap delta delta

theorem loopStill {u} (j : Par loop u) : u = loop := by
  have d : ∀ {u}, Par delta u → u = delta := by
    intro u h
    cases h with
    | abs a => cases a with
      | app b c => cases b; cases c; rfl
  cases j with
  | app h k => rw [d h,d k]; rfl
  | beta h k =>
    rw [d k]
    cases h with
    | app a b => cases a; cases b; rfl

end FrontierResearch

/-!
A delayed self application for the Plotkin construction.
The final argument is the function itself. Until that argument arrives
the two paths carrying x and z are guarded by a variable.
-/
namespace FrontierResearch.Trace
open T
local infixl:72 " ⬝ " => T.ap
abbrev wk := ren Nat.succ
def port (i) := markers 3 i

/-- At a full call, f u (f x r n f z) t f. The ports of the state t
provide the payload u, the next auxiliary term r and the next state n. -/
def core (x z u r n t : T) :=
  v 0 ⬝ u ⬝ (v 0 ⬝ x ⬝ r ⬝ n ⬝ v 0 ⬝ z) ⬝ t ⬝ v 0
def pre (x z : T) :=
  core x z (v 1 ⬝ port 2) (v 1 ⬝ port 1) (v 1 ⬝ port 0) (v 1)
def engine := lam (lam (lam (lam (pre (v 3) (v 2)))))
def fire (x z t) := engine ⬝ x ⬝ z ⬝ t ⬝ engine

theorem shut : Closed engine := by
  simp [engine, Closed, pre, core, port, markers]
theorem normal : Normal engine := by
  simp [engine, pre, core, port, markers, Head]

theorem unfoldFire (x z t) : fire x z t ≈β
    fire (t ⬝ port 2) (fire x (t ⬝ port 1) (t ⬝ port 0) ⬝ z) t := by
  let a := push engine (push t (push z (one x)))
  have j := full 4 (pre (v 3) (v 2)) a
  simp only [feed,fill,pre,core,port,markers,wrap,sub,ext,one,push,a] at j
  exact j

theorem unren {p r q} (h : Par (ren r p) q) : ∃ u, Par p u ∧ q = ren r u := by
  induction p generalizing r q with
  | v => cases h; exact ⟨_,.var _,rfl⟩
  | lam b ih =>
    cases h with
    | abs j =>
      obtain ⟨_,a,rfl⟩ := ih j
      exact ⟨_,.abs a,rfl⟩
  | ap p u ip iu =>
    simp only [ren] at h
    generalize e : ren r p = f at h
    cases h with
    | app j g =>
      rw [← e] at j
      obtain ⟨_,a,rfl⟩ := ip j
      obtain ⟨_,b,rfl⟩ := iu g
      exact ⟨_,.app a b,rfl⟩
    | beta j g =>
      cases p with
      | v | ap => contradiction
      | lam =>
        rw [← lam.inj e] at j
        obtain ⟨_,a,w⟩ := ip (.abs j)
        obtain ⟨_,b,rfl⟩ := iu g
        cases a with
        | abs a =>
          rw [lam.inj w,betaRen]
          exact ⟨_,.beta a b,rfl⟩

theorem coreStep {x z u r n t a} (h : Par (core x z u r n t) a) :
    ∃ x' z' u' r' n' t', a = core x' z' u' r' n' t' ∧
      Par x x' ∧ Par z z' ∧ Par u u' ∧ Par r r' ∧ Par n n' ∧ Par t t' := by
  cases h with
  | app h e =>
    cases e
    cases h with
    | app h ht =>
      cases h with
      | app h j =>
        cases h with
        | app h hu =>
          cases h
          cases j with
          | app j hz =>
            cases j with
            | app j d =>
              cases d
              cases j with
              | app j hn =>
                cases j with
                | app j hr =>
                  cases j with
                  | app j hx =>
                    cases j
                    exact ⟨_,_,_,_,_,_,rfl,hx,hz,hu,hr,hn,ht⟩

theorem preStep {x z a} (h : Par (pre x z) a) :
    ∃ x' z', a = pre x' z' ∧ Par x x' ∧ Par z z' := by
  obtain ⟨_,_,_,_,_,_,rfl,hx,hz,hu,hr,hn,ht⟩ := coreStep h
  have e {i b} (h : Par (v 1 ⬝ port i) b) : b = v 1 ⬝ port i :=
    still (by simp [port,markers,Head]) h
  cases ht
  rw [e hu,e hr,e hn]
  exact ⟨_,_,rfl,hx,hz⟩

def stage1 (x z t) :=
  lam (lam (lam (pre (wk (wk (wk x))) (v 2)))) ⬝ z ⬝ t ⬝ engine
def stage2 (x z t) :=
  lam (lam (pre (wk (wk x)) (wk (wk z)))) ⬝ t ⬝ engine
def stage3 (x z u r n t) :=
  lam (core (wk x) (wk z) u r n t) ⬝ engine

/-- The two flags track a distinguished occurrence inside Ω y or in
a trailing argument. A false flag imposes no condition on that slot. -/
def token := loop ⬝ v 0
inductive Flight : Bool → T → Prop where
  | call {i j x z t} (a : i = true → x = token) (b : j = true → Flight true z) :
      Flight (i || j) (fire x z t)
  | oneArg {i j x z t} (a : i = true → x = token) (b : j = true → Flight true z) :
      Flight (i || j) (stage1 x z t)
  | twoArgs {i j x z t} (a : i = true → x = token) (b : j = true → Flight true z) :
      Flight (i || j) (stage2 x z t)
  | threeArgs {i j x z u r n t} (a : i = true → x = token) (b : j = true → Flight true z) :
      Flight (i || j) (stage3 x z u r n t)
  | extra {i j p z} (a : Flight i p) (b : j = true → Flight true z) :
      Flight (i || j) (p ⬝ z)

theorem Flight.head {i p} (h : Flight i p) : Head p := by cases h <;> intro _ e <;> contradiction

theorem keep {x y} {i : Bool} (h : i = true → x = token) (r : Par x y) :
    i = true → y = token := by
  intro e
  rw [h e] at r
  cases r with
  | app a b => cases b; rw [loopStill a]; rfl

theorem dropWk (a p) : sub (one a) (wk p) = p := by
  simp [wk,subRen,one]

theorem throughWk (s p) : sub (ext s) (wk p) = wk (sub s p) := by
  simp [wk,subRen,renSub,ext]

theorem trail {i j : Bool} {x z r n} (a : i = true → x = token)
    (b : j = true → Flight true z) (h : (i || j) = true) : Flight true (fire x r n ⬝ z) := by
  rw [← h]
  have k : Flight i (fire x r n) := by
    simpa using Flight.call (z:=r) (t:=n) (j:=false) a (by simp)
  exact .extra k b

theorem Flight.step {k p q} (h : Flight k p) (step : Par p q) : Flight k q := by
  induction h generalizing q with
  | @call i j x z t a b ih =>
    cases step with
    | app f e =>
      rw [still normal e]
      cases f with
      | app g _ =>
        cases g with
        | app l hz =>
          cases l with
          | app k hx =>
            rw [still normal k]
            exact .call (keep a hx) (fun h => ih h hz)
          | beta k hx =>
            rw [still (p:=lam (lam (lam (pre (v 3) (v 2))))) normal k]
            exact .oneArg (keep a hx) (fun h => ih h hz)
  | @oneArg i j x z t a b ih =>
    cases step with
    | app f e =>
      rw [still normal e]
      cases f with
      | app g _ =>
        cases g with
        | app l hz =>
          cases l with
          | abs l => cases l with
            | abs l => cases l with
              | abs l =>
                obtain ⟨_,_,rfl,hx,h⟩ := preStep l
                cases h
                obtain ⟨_,u,rfl⟩ := unren hx
                obtain ⟨_,w,rfl⟩ := unren u
                obtain ⟨_,c,rfl⟩ := unren w
                exact .oneArg (keep a c) (fun h => ih h hz)
        | beta l hz =>
          cases l with
          | abs l => cases l with
            | abs l =>
              obtain ⟨_,_,rfl,hx,h⟩ := preStep l
              cases h
              obtain ⟨_,u,rfl⟩ := unren hx
              obtain ⟨_,w,rfl⟩ := unren u
              obtain ⟨x',c,rfl⟩ := unren w
              have eq (q) : sub (one q) (lam (lam (pre (wk (wk (wk x'))) (v 2)))) =
                  lam (lam (pre (wk (wk x')) (wk (wk q)))) := by
                simp only [pre,core,sub,throughWk,dropWk]
                rfl
              rw [eq]
              exact .twoArgs (keep a c) (fun h => ih h hz)
  | @twoArgs i j x z t a b ih =>
    cases step with
    | app f e =>
      rw [still normal e]
      cases f with
      | app l _ =>
        cases l with
        | abs l => cases l with
          | abs l =>
            obtain ⟨_,_,rfl,hx,hz⟩ := preStep l
            obtain ⟨_,u,rfl⟩ := unren hx
            obtain ⟨_,c,rfl⟩ := unren u
            obtain ⟨_,w,rfl⟩ := unren hz
            obtain ⟨_,d,rfl⟩ := unren w
            exact .twoArgs (keep a c) (fun h => ih h d)
      | beta l _ =>
        cases l with
        | abs l =>
          obtain ⟨_,_,rfl,hx,hz⟩ := preStep l
          obtain ⟨_,u,rfl⟩ := unren hx
          obtain ⟨_,c,rfl⟩ := unren u
          obtain ⟨_,w,rfl⟩ := unren hz
          obtain ⟨_,d,rfl⟩ := unren w
          simp only [pre,core,sub,throughWk,dropWk]
          exact .threeArgs (keep a c) (fun h => ih h d)
  | @threeArgs i j x z u r n t a b ih =>
    cases step with
    | app l e =>
      rw [still normal e]
      cases l with
      | abs l =>
        obtain ⟨_,_,_,_,_,_,rfl,hx,hz,_⟩ := coreStep l
        obtain ⟨_,c,rfl⟩ := unren hx
        obtain ⟨_,d,rfl⟩ := unren hz
        exact .threeArgs (keep a c) (fun h => ih h d)
    | beta l e =>
      rw [still normal e]
      obtain ⟨_,_,_,_,_,_,rfl,hx,hz,_⟩ := coreStep l
      obtain ⟨_,c,rfl⟩ := unren hx
      obtain ⟨_,d,rfl⟩ := unren hz
      simp only [core,sub,dropWk,one]
      refine Flight.call (i:=false) (j:=i || j) (by simp) ?_
      intro h
      exact trail (keep a c) (fun h => ih h d) h
  | extra a b ia ib =>
    cases step with
    | app f z => exact .extra (ia f) (fun h => ib h z)
    | beta => exact (a.head _ rfl).elim

/-- A free occurrence in immediate argument position, at binder depth d. -/
@[simp] def Hit (d : Nat) : T → Prop
  | v _ => False
  | ap f a => a = v d ∨ Hit d f ∨ Hit d a
  | lam p => Hit (d+1) p

theorem hitRen {p d} (h : Hit d p) (r) : Hit (r d) (ren r p) := by
  induction p generalizing d r with
  | v => contradiction
  | lam p ih => exact ih (d:=d+1) h (up r)
  | ap f a i j =>
    rcases h with rfl|l|l
    · exact .inl rfl
    · exact .inr (.inl (i l _))
    · exact .inr (.inr (j l _))

theorem rise {p d} (h : Hit d p) : Hit (d+1) (wk p) := hitRen h Nat.succ

theorem coreHit {x z d u r n t} (h : Hit d x ∨ Hit d z) :
    Hit d (core x z u r n t) := by
  simp only [core,Hit]
  rcases h with a|b <;> simp [*]

theorem Flight.hit {k p} (j : Flight k p) (e : k = true) : Hit 0 p := by
  have base : Hit 0 token := .inl rfl
  induction j with
  | call a _ ih =>
    rcases Bool.or_eq_true_iff.mp e with l|r
    · simp [fire,a l,base]
    · simp [fire,ih r rfl]
  | oneArg a _ ih =>
    rcases Bool.or_eq_true_iff.mp e with l|r
    · rw [a l]
      have u := rise (rise (rise base))
      simp [stage1,pre,core,u]
    · simp [stage1,ih r rfl]
  | twoArgs a _ ih =>
    refine .inr (.inl (.inr (.inl (coreHit ?_))))
    rcases Bool.or_eq_true_iff.mp e with l|r
    · exact .inl (rise (rise (by rw [a l]; exact base)))
    · exact .inr (rise (rise (ih r rfl)))
  | threeArgs a _ ih =>
    refine .inr (.inl (coreHit ?_))
    rcases Bool.or_eq_true_iff.mp e with l|r
    · exact .inl (rise (by rw [a l]; exact base))
    · exact .inr (rise (ih r rfl))
  | extra _ _ i j =>
    rcases Bool.or_eq_true_iff.mp e with l|r
    · exact .inr (.inl (i l))
    · exact .inr (.inr (j r rfl))

def shield (d : Nat) := loop ⬝ lam (v (d+1) ⬝ v 0)

inductive Protected : Nat → T → Prop where
  | var : i ≠ d → Protected d (v i)
  | pair : Protected d f → Protected d a → Protected d (ap f a)
  | abs : Protected (d+1) b → Protected d (lam b)
  | hide : Protected d (shield d)

theorem Protected.miss {d t} (g : Protected d t) : ¬ Hit d t := by
  induction g with
  | var => simp
  | pair _ a i j =>
    have h : ∀ k, Protected k (v k) → False := by
      intro k l
      cases l with
      | var b => exact b rfl
    simp only [Hit,i,j,or_false]
    intro e
    cases e
    exact h _ a
  | abs _ ih => exact ih
  | hide => simp [shield,loop,delta]

theorem Protected.rename {p d e} {r : Nat → Nat} (g : Protected d p)
    (h : r d = e) (j : ∀ i, i ≠ d → r i ≠ e) : Protected e (ren r p) := by
  induction g generalizing e r with
  | var a => exact .var (j _ a)
  | pair _ _ i k => exact .pair (i h j) (k h j)
  | abs _ i =>
    apply Protected.abs
    apply i (r:=up r) (e:=e+1) (congrArg Nat.succ h)
    intro l b
    cases l with
    | zero => simp [up]
    | succ l => exact fun w => j l (by omega) (Nat.succ.inj w)
  | hide =>
    have a : Closed loop := by simp [Closed,loop,delta]
    simp only [shield,ren,fixedRen a,up,h]
    exact .hide

theorem Protected.inst {p d e} {s : Env} (g : Protected d p)
    (h : s d = v e) (j : ∀ i, i ≠ d → Protected e (s i)) : Protected e (sub s p) := by
  induction g generalizing e s with
  | var a => exact j _ a
  | pair _ _ i k => exact .pair (i h j) (k h j)
  | abs _ i =>
    apply Protected.abs
    apply i (by simp [ext,h])
    intro l b
    cases l with
    | zero => exact .var (by omega)
    | succ l => exact (j l (by omega)).rename rfl (by intros; omega)
  | hide =>
    have a : Closed loop := by simp [Closed,loop,delta]
    simp only [shield,sub,fixed a,ext,h,ren]
    exact .hide

theorem Protected.step {p q d} (g : Protected d p) (j : Par p q) : Protected d q := by
  induction j generalizing d with
  | var => exact g
  | abs _ i => cases g with | abs a => exact .abs (i a)
  | app a b i k =>
    cases g with
    | pair l r => exact .pair (i l) (k r)
    | hide =>
      have n : Normal (lam (ap (v (d+1)) (v 0))) := by simp [Head]
      rw [loopStill a,still n b]
      exact .hide
  | beta _ _ i k =>
    cases g with
    | pair l r =>
      cases l with
      | abs a =>
        apply (i a).inst (s:=one _) (e:=d) rfl
        intro index h
        cases index with
        | zero => exact k r
        | succ index => exact .var (by omega)

theorem closedSafe {p n} (h : Scope n p) : Protected n p := by
  induction p generalizing n with
  | v => exact .var (Nat.ne_of_lt h)
  | ap _ _ f a => exact .pair (f h.1) (a h.2)
  | lam _ b => exact .abs (b h)

theorem separate {z t} (a : Closed z) (b : Closed t) :
    ¬ fire token z t ≈β fire (shield 0) z t := by
  have i : Flight true (fire token z t) :=
    Flight.call (i:=true) (j:=false) (by simp) (by simp)
  have j : Protected 0 (fire (shield 0) z t) :=
    .pair (.pair (.pair (.pair (closedSafe shut) .hide) (closedSafe a)) (closedSafe b)) (closedSafe shut)
  rintro ⟨_,_,_,f,g⟩
  have left : ∀ {n p q}, Run n p q → Flight true p → Flight true q := by
    intro n p q r l
    induction r with
    | nil => exact l
    | step r _ ih => exact ih (l.step r)
  have right : ∀ {n p q}, Run n p q → Protected 0 p → Protected 0 q := by
    intro n p q r l
    induction r with
    | nil => exact l
    | step r _ ih => exact ih (l.step r)
  exact (right g j).miss ((left f i).hit rfl)

end FrontierResearch.Trace

/-! ## 6. Use the enumeration to prove agreement on every closed input -/

/-!
For each state s let B s be the sample and N s the successor. Mutually
generate a table T s and a term G s. The three ports of T s return
Ω (B s), G (N s), T (N s). The second equation, for G s, is the other
route through the same beta diagram. See Statman and Barendregt (1999),
§2. The last-argument discipline of Trace is needed for open separation.
-/
namespace FrontierResearch.Plotkin
open T Trace
local infixl:72 " ⬝ " => T.ap

def eta (x : T) := lam (wk x ⬝ v 0)
def pair (u w : T) := lam (v 0 ⬝ wk u ⬝ wk w)
def triple (u w t : T) := lam (v 0 ⬝ wk u ⬝ wk w ⬝ wk t)

theorem firstOf (u w) : pair u w ⬝ konst ≈β u := by
  unfold pair
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,dropWk,one]
  exact (full 2 (v 1) (push w (one u)))

theorem secondOf (u w) : pair u w ⬝ second ≈β w := by
  unfold pair
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,dropWk,one]
  exact (full 2 (v 0) (push w (one u)))

theorem ports (u w t) {i} (h : i < 3) :
    triple u w t ⬝ port i ≈β push t (push w (one u)) i := by
  unfold triple
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,dropWk,one]
  have e := full 3 (v i) (push t (push w (one u)))
  rw [sub,slot h] at e
  exact e

theorem subPair (s a b) : sub s (pair a b) = pair (sub s a) (sub s b) := by
  simp only [pair,sub,throughWk]; rfl

theorem subTriple (s a b c) :
    sub s (triple a b c) = triple (sub s a) (sub s b) (sub s c) := by
  simp only [triple,sub,throughWk]; rfl

theorem subEta (s a) : sub s (eta a) = eta (sub s a) := by
  simp only [eta,sub,throughWk]; rfl

theorem subFire (s a b c) :
    sub s (fire a b c) = fire (sub s a) (sub s b) (sub s c) := by
  simp only [fire,sub,fixed shut]

theorem fixedI (s) : sub s konst = konst := rfl
theorem fixedJ (s) : sub s second = second := rfl
theorem fixedLoop (s) : sub s loop = loop := rfl

def rhs (n b r s : T) :=
  let next := r ⬝ (n ⬝ s)
  let t := next ⬝ konst
  let g := next ⬝ second
  pair (triple (loop ⬝ (b ⬝ s)) g t)
    (fire (loop ⬝ eta (b ⬝ s)) g t ⬝ (r ⬝ s ⬝ second))

theorem substRhs (σ n b r s) : sub σ (rhs n b r s) =
    rhs (sub σ n) (sub σ b) (sub σ r) (sub σ s) := by
  simp only [rhs,subPair,subTriple,subFire,subEta,sub,fixedI,fixedJ,fixedLoop]

def run (n b : T) :=
  let w := lam (lam (rhs n b (v 1 ⬝ v 1) (v 0)))
  w ⬝ w

theorem bigger {p} (h : Closed p) (k) : Scope k p := by
  simpa [fixedRen h] using scopeRen (r:=id) (m:=k) h (by intros; omega)

theorem runClosed {n b} (hn : Closed n) (hb : Closed b) : Closed (run n b) := by
  have j : Scope 3 b := bigger hb _
  have riseScope {p k} (e : Scope k p) : Scope (k+1) (wk p) :=
    scopeRen e (fun _ a => Nat.succ_lt_succ a)
  have f {u w t} (a : Scope 2 u) (c : Scope 2 w) (d : Scope 2 t) :
      Scope 2 (triple u w t) :=
    ⟨⟨⟨by change 0 < 3; omega, riseScope a⟩,riseScope c⟩,riseScope d⟩
  have g {u w} (a : Scope 2 u) (c : Scope 2 w) : Scope 2 (pair u w) :=
    ⟨⟨by change 0 < 3; omega,riseScope a⟩,riseScope c⟩
  have e : Scope 2 (rhs n b (v 1 ⬝ v 1) (v 0)) := by
    apply g
    · apply f <;> simp [loop,delta,bigger hn 2,bigger hb 2,konst,second]
    · have z := bigger shut 2
      simp [fire,eta,wk,loop,delta,bigger hn 2,z,konst,second,fixedRen hb]
      exact j
  exact ⟨e,e⟩

theorem unroll {n b} (hn : Closed n) (hb : Closed b) (s) :
    run n b ⬝ s ≈β rhs n b (run n b) s := by
  let w := lam (lam (rhs n b (v 1 ⬝ v 1) (v 0)))
  have e := full 2 (rhs n b (v 1 ⬝ v 1) (v 0)) (push s (one w))
  rw [substRhs, fixed hn, fixed hb] at e
  exact e

def state (n b s) := run n b ⬝ s ⬝ konst
def aux (n b s) := run n b ⬝ s ⬝ second
def test (n b s x) := fire (loop ⬝ x) (aux n b s) (state n b s)

theorem stateRule {n b} (hn : Closed n) (hb : Closed b) (s) :
    state n b s ≈β triple (loop ⬝ (b ⬝ s)) (aux n b (n ⬝ s)) (state n b (n ⬝ s)) :=
  ((unroll hn hb s).app (.refl konst)).trans (firstOf ..)

theorem auxRule {n b} (hn : Closed n) (hb : Closed b) (s) :
    aux n b s ≈β test n b (n ⬝ s) (eta (b ⬝ s)) ⬝ aux n b s :=
  ((unroll hn hb s).app (.refl second)).trans (secondOf ..)

theorem fireCongr {x x' z z' t t'} (a : x ≈β x') (c : z ≈β z') (d : t ≈β t') :
    fire x z t ≈β fire x' z' t' :=
  ((((Conv.refl _).app a).app c).app d).app (.refl _)

def context (n b s x) :=
  fire (loop ⬝ (b ⬝ s)) (x ⬝ aux n b s) (state n b s)

theorem advance {n b} (hn : Closed n) (hb : Closed b) (s x) :
    test n b s x ≈β context n b s (test n b (n ⬝ s) x) := by
  have p (i) (e : i < 3) := ((stateRule hn hb s).app (.refl (port i))).trans
    (ports _ _ _ e)
  exact (unfoldFire ..).trans (fireCongr (p 2 (by decide))
    ((fireCongr (.refl _) (p 1 (by decide)) (p 0 (by decide))).app (.refl _)) (.refl _))

theorem sample {n b} (hn : Closed n) (hb : Closed b) (s) :
    test n b s (b ⬝ s) ≈β test n b s (eta (b ⬝ s)) :=
  (fireCongr (.refl _) (auxRule hn hb s) (.refl _)).trans (advance hn hb s _).symm

theorem etaCongr {x y} (e : x ≈β y) : eta x ≈β eta y :=
  ((e.map wk (fun h => h.rename _)).app (.refl _)).abs

theorem propagate {n b} (hn : Closed n) (hb : Closed b) (s x) (k : Nat)
    (e : b ⬝ Nat.repeat (ap n) k s ≈β x) : test n b s x ≈β test n b s (eta x) := by
  have back (l : Nat)
      (h : test n b (Nat.repeat (ap n) l s) x ≈β test n b (Nat.repeat (ap n) l s) (eta x)) :
      test n b s x ≈β test n b s (eta x) := by
    induction l with
    | zero => exact h
    | succ l ih =>
      let q := Nat.repeat (ap n) l s
      apply ih
      apply (changeSides (advance hn hb q x) (advance hn hb q (eta x))).mpr
      exact fireCongr (.refl _) (h.app (.refl _)) (.refl _)
  apply back k
  exact (fireCongr ((Conv.refl _).app e.symm) (.refl _) (.refl _)).trans
    ((sample hn hb _).trans (fireCongr ((Conv.refl _).app (etaCongr e)) (.refl _) (.refl _)))

theorem witness {s n b} (hs : Closed s) (hn : Closed n) (hb : Closed b)
    (all : ∀ x, Closed x → ∃ k, b ⬝ Nat.repeat (ap n) k s ≈β x) :
    ∃ h, Closed h ∧ (∀ x, Closed x → h ⬝ x ≈β h ⬝ eta x) ∧
      ¬ (h ⬝ v 0 ≈β h ⬝ eta (v 0)) := by
  have a : Closed (aux n b s) := ⟨⟨runClosed hn hb,hs⟩, by simp [second]⟩
  have c : Closed (state n b s) := ⟨⟨runClosed hn hb,hs⟩, by simp [konst]⟩
  let h := lam (test n b s (v 0))
  have eval (x) : h ⬝ x ≈β test n b s x := by
    unfold h
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [test,subFire,sub,sub,fixedLoop,fixed a,fixed c]
    exact .refl _
  refine ⟨h,?_,?_,?_⟩
  · have l : Closed loop := by simp [Closed,loop,delta]
    exact ⟨⟨⟨⟨bigger shut 1,bigger l 1,by change 0 < 1; decide⟩,
      bigger a 1⟩,bigger c 1⟩,bigger shut 1⟩
  · intro x hx
    obtain ⟨k,e⟩ := all x hx
    exact (changeSides (eval x) (eval (eta x))).mpr (propagate hn hb _ x k e)
  · intro j
    exact separate a c ((changeSides (eval _) (eval _)).mp j)

end FrontierResearch.Plotkin

/-! ## 7. The unconditional theorem -/

open FrontierResearch

/-- The universal quantifier over marker pairs is inhabited. -/
theorem binaryMarkers : Markers 2 (markers 2) := selectors 2

theorem binaryDeedSeparation : ProtectedArgument.BinarySeparation := by
  obtain ⟨s, n, b, hs, hn, hb, en⟩ := Programs.enumeration
  obtain ⟨h, ch, agree, diff⟩ := Plotkin.witness hs hn hb en
  exact ProtectedArgument.binaryFromProbe ch agree diff

#print ProtectedArgument.BinarySeparation
#check binaryDeedSeparation
#print axioms binaryDeedSeparation
#print axioms binaryMarkers
#print axioms FrontierResearch.beta_iff
