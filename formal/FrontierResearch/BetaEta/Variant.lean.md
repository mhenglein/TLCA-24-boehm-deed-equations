# A Lean companion for the βη reading

The code blocks in this file form one module, separate from the β library.
Run `python3.12 experiments/beta-eta/verify.py` at the repository root.
The script extracts the blocks in order and replays the compiled result.
The first block defines the least βη congruence. The η rule uses weakening
to make its fresh-variable condition explicit.

```lean
import FrontierResearch.Decision
import FrontierResearch.Classification
import FrontierResearch.Inverse
import FrontierResearch.Slice

namespace FrontierResearch.BetaEta
open T Plotkin Trace
local infixl:72 " ⬝ " => T.ap

inductive Eqv : T → T → Prop where
  | beta : Conv p q → Eqv p q
  | eta (p) : Eqv (Plotkin.eta p) p
  | app : Eqv f g → Eqv a b → Eqv (ap f a) (ap g b)
  | abs : Eqv p q → Eqv (lam p) (lam q)
  | symm : Eqv p q → Eqv q p
  | trans : Eqv p q → Eqv q r → Eqv p r

local infix:50 " ≃ₑ " => Eqv

theorem Eqv.refl (p) : p ≃ₑ p := .beta (.refl _)

theorem Eqv.inst {p q} (e : p ≃ₑ q) (s : Env) : sub s p ≃ₑ sub s q := by
  induction e generalizing s with
  | beta h => exact .beta (h.inst s)
  | eta p => rw [subEta]; exact .eta _
  | app _ _ f a => exact .app (f _) (a _)
  | abs _ h => exact .abs (h _)
  | symm _ h => exact (h _).symm
  | trans _ _ h k => exact (h _).trans (k _)

theorem Eqv.rename {p q} (e : p ≃ₑ q) (r) : ren r p ≃ₑ ren r q := by
  simpa only [renSub,subId] using
    (show ren r (sub v p) ≃ₑ ren r (sub v q) by
      rw [renSub,renSub]; exact e.inst _)

theorem Eqv.sides {a b c d} (e : a ≃ₑ c) (j : b ≃ₑ d) :
    (a ≃ₑ b) ↔ (c ≃ₑ d) :=
  ⟨fun h => e.symm.trans (h.trans j),fun h => e.trans (h.trans j.symm)⟩

theorem equivSub {s u : Env} (h : ∀ i, s i ≃ₑ u i) (p : T) : sub s p ≃ₑ sub u p := by
  induction p generalizing s u with
  | v i => exact h i
  | ap _ _ f a => exact .app (f h) (a h)
  | lam _ b =>
    apply Eqv.abs
    apply b
    intro i
    cases i with
    | zero => exact .refl _
    | succ i => exact (h i).rename _

theorem wrapIff (n p q) : wrap n p ≃ₑ wrap n q ↔ p ≃ₑ q := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    refine ⟨fun e => ih.mp ?_,fun h => (ih.mpr h).abs⟩
    exact (Eqv.sides (.beta (openLambda _)) (.beta (openLambda _))).mp
      ((e.rename Nat.succ).app (.refl _))

theorem lossCollapses (n g h) :
    Universal.right n g h (eta (v n)) ≃ₑ Universal.right n g h (v n) :=
  .app (.refl _) (.app (.refl _) (.eta _))
```

## Distinct normal forms

Use parallel βη steps. To join the overlap at (λx.f x) a, both branches
are steps from the strictly smaller term f a, by parallel substitution.
At λx.(λy.p) x, opening the abstraction gives a step on λy.p.
A step cannot introduce dependence on a dropped variable.

```lean
inductive Step : T → T → Prop where
  | var (i) : Step (v i) (v i)
  | app : Step f g → Step a b → Step (ap f a) (ap g b)
  | abs : Step p q → Step (lam p) (lam q)
  | beta : Step p q → Step a b → Step (ap (lam p) a) (sub (one b) q)
  | eta : Step p q → Step (Plotkin.eta p) q

theorem stay (t) : Step t t := by
  induction t <;> constructor <;> assumption

theorem renEta (r p) : ren r (eta p) = eta (ren r p) := by
  simp only [eta,wk,ren,renRen]
  rfl

theorem Step.rename {p q} (h : Step p q) (r) : Step (ren r p) (ren r q) := by
  induction h generalizing r with
  | var => constructor
  | app _ _ f a => exact .app (f _) (a _)
  | abs _ b => exact .abs (b _)
  | beta _ _ b a => rw [← betaRen]; exact .beta (b _) (a _)
  | eta _ f => rw [renEta]; exact .eta (f _)

theorem Step.inst {p q} (h : Step p q) {s u : Env} (e : ∀ i, Step (s i) (u i)) :
    Step (sub s p) (sub u q) := by
  have lift : ∀ {s u : Env}, (∀ i, Step (s i) (u i)) → ∀ i, Step (ext s i) (ext u i) := by
    intro s u j i
    cases i with
    | zero => exact .var 0
    | succ i => exact (j i).rename _
  induction h generalizing s u with
  | var i => exact e i
  | app _ _ f a => exact .app (f e) (a e)
  | abs _ b => exact .abs (b (lift e))
  | beta _ _ b a => rw [← betaSub]; exact .beta (b (lift e)) (a e)
  | eta _ f => rw [subEta]; exact .eta (f e)

theorem Step.plug {p q a b} (h : Step p q) (j : Step a b) :
    Step (sub (one a) p) (sub (one b) q) := by
  apply h.inst
  intro i
  cases i with
  | zero => exact j
  | succ i => exact .var i

theorem Step.agreeRen {p q} (h : Step p q) {r s} (e : ren r p = ren s p) :
    ren r q = ren s q := by
  induction h generalizing r s with
  | var => exact e
  | app _ _ f a =>
    obtain ⟨l,k⟩ := ap.inj e
    rw [ren,ren,f l,a k]
  | abs _ b => exact congrArg lam (b (lam.inj e))
  | beta _ _ f a =>
    obtain ⟨l,k⟩ := ap.inj e
    rw [← betaRen,← betaRen,f (lam.inj l),a k]
  | eta _ f =>
    rw [renEta,renEta] at e
    exact f (by simpa only [dropWk] using congrArg (sub (one ident)) (ap.inj (lam.inj e)).1)

theorem unshift {f g} (h : Step (wk f) g) : ∃ u, Step f u ∧ g = wk u := by
  let r := fun i : Nat => i - 1
  have back (t) : ren r (wk t) = t := by
    rw [wk,renRen]
    exact Observe.renSame (by intros; unfold r; omega)
  have idRen (t) : ren id t = t := Observe.renSame (by intros; rfl)
  have j := h.rename r
  rw [back] at j
  refine ⟨_,j,?_⟩
  rw [wk,renRen]
  have same := h.agreeRen (r:=id) (s:=fun i => Nat.succ (r i)) (by
    rw [idRen,← renRen,back])
  simpa only [idRen] using same

@[simp] def mass : T → Nat
  | v _ => 1
  | lam t => mass t + 1
  | ap f a => mass f + mass a + 1

@[simp] theorem massRen (t r) : mass (ren r t) = mass t := by
  induction t generalizing r <;> simp_all

def Meet (p q : T) := ∃ z, Step p z ∧ Step q z

theorem Meet.swap {p q} : Meet p q → Meet q p
  | ⟨_,x,y⟩ => ⟨_,y,x⟩

def Diamond (p : T) := ∀ {q r}, Step p q → Step p r → Meet q r

theorem betaApp {p q a b f d} (small : ∀ t, mass t < mass (lam p ⬝ a) → Diamond t)
    (body : Step p q) (arg : Step a b) (func : Step (lam p) f) (other : Step a d) :
    Meet (sub (one b) q) (f ⬝ d) := by
  cases func with
  | abs y =>
    obtain ⟨_,l,r⟩ := small p (by simp; omega) body y
    obtain ⟨_,u,w⟩ := small a (by simp; omega) arg other
    exact ⟨_,l.plug u,.beta r w⟩
  | @eta z _ y =>
    have h := body.plug arg
    rw [sub,dropWk,sub,one] at h
    exact small (z ⬝ a) (by simp [wk]; omega) h (.app y other)

theorem etaBody {f g b} (small : Diamond f) (h : Step f g)
    (j : Step (wk f ⬝ v 0) b) : Meet g (lam b) := by
  generalize eq : wk f = t at j
  cases j with
  | app x y =>
    cases y
    rw [← eq] at x
    obtain ⟨_,z,rfl⟩ := unshift x
    obtain ⟨_,l,r⟩ := small h z
    exact ⟨_,l,.eta r⟩
  | beta x y =>
    cases y
    cases f with
    | v | ap => contradiction
    | lam p =>
      cases eq
      have k := x.plug (.var 0)
      rw [subRen] at k
      have drop : (fun i => one (v 0) (up Nat.succ i)) = v := by
        funext i; cases i <;> rfl
      rw [drop,subId] at k
      exact small h (.abs k)

theorem diamondAux (n : Nat) (p) (hp : mass p < n) : Diamond p := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    have small (t) (ht : mass t < mass p) : Diamond t := ih t (by omega)
    intro q r x y
    cases x with
    | var i => exact ⟨_,y,stay _⟩
    | @abs a b l =>
      cases y with
      | abs j =>
        obtain ⟨_,s,t⟩ := small a (by simp) l j
        exact ⟨_,.abs s,.abs t⟩
      | @eta f _ j => exact (etaBody (small f (by simp [wk]; omega)) j l).swap
    | @eta f g l =>
      have sf : Diamond f := small f (by simp [eta,wk]; omega)
      generalize eq : eta f = z at y
      cases y with
      | abs j => cases eq; exact etaBody sf l j
      | eta j =>
        have e := congrArg (sub (one ident)) (ap.inj (lam.inj eq)).1
        simp only [dropWk] at e
        cases e
        exact sf l j
      | var | app | beta => contradiction
    | @app f g a b l u =>
      cases y with
      | app j k =>
        obtain ⟨_,i,t⟩ := small f (by simp; omega) l j
        obtain ⟨_,m,w⟩ := small a (by simp; omega) u k
        exact ⟨_,.app i m,.app t w⟩
      | beta j k => exact (betaApp small j k l u).swap
    | @beta p q a b l u =>
      cases y with
      | app j k => exact betaApp small l u j k
      | beta j k =>
        obtain ⟨_,i,t⟩ := small p (by simp; omega) l j
        obtain ⟨_,m,w⟩ := small a (by simp; omega) u k
        exact ⟨_,i.plug m,t.plug w⟩

theorem diamond (p) : Diamond p := diamondAux (mass p+1) p (Nat.lt_succ_self _)

inductive Path : T → T → Prop where
  | nil : Path p p
  | more : Step p q → Path q r → Path p r

theorem Path.cat {p q r} (x : Path p q) (y : Path q r) : Path p r := by
  induction x with
  | nil => exact y
  | more a _ ih => exact .more a (ih y)

theorem Path.map {p q} (x : Path p q) (f : T → T)
    (e : ∀ {a b}, Step a b → Step (f a) (f b)) : Path (f p) (f q) := by
  induction x with
  | nil => exact .nil
  | more a _ ih => exact .more (e a) ih

theorem stripStep {p q r} (x : Step p q) (y : Path p r) :
    ∃ z, Path q z ∧ Step r z := by
  induction y generalizing q with
  | nil => exact ⟨_,.nil,x⟩
  | more a _ ih =>
    obtain ⟨_,b,c⟩ := diamond _ x a
    obtain ⟨_,d,e⟩ := ih c
    exact ⟨_,.more b d,e⟩

theorem gridSteps {p q r} (x : Path p q) (y : Path p r) :
    ∃ z, Path q z ∧ Path r z := by
  induction x generalizing r with
  | nil => exact ⟨_,y,.nil⟩
  | more a _ ih =>
    obtain ⟨_,b,c⟩ := stripStep a y
    obtain ⟨_,d,e⟩ := ih b
    exact ⟨_,d,.more c e⟩

theorem fromRun {n p q} (h : Run n p q) : Path p q := by
  have step {t u} (s : Par t u) : Step t u := by
    induction s with
    | var => constructor
    | app _ _ l r => exact .app l r
    | abs _ b => exact .abs b
    | beta _ _ l r => exact .beta l r
  induction h with
  | nil => exact .nil
  | step a _ ih => exact .more (step a) ih

theorem join {p q} (e : p ≃ₑ q) : ∃ z, Path p z ∧ Path q z := by
  induction e with
  | beta h =>
    obtain ⟨_,_,_,l,r⟩ := h
    exact ⟨_,fromRun l,fromRun r⟩
  | eta p => exact ⟨_,.more (.eta (stay p)) .nil,.nil⟩
  | symm _ a =>
    obtain ⟨_,l,r⟩ := a
    exact ⟨_,r,l⟩
  | trans _ _ a b =>
    obtain ⟨_,l,r⟩ := a
    obtain ⟨_,u,w⟩ := b
    obtain ⟨_,x,y⟩ := gridSteps r u
    exact ⟨_,l.cat x,w.cat y⟩
  | abs _ a =>
    obtain ⟨_,l,r⟩ := a
    exact ⟨_,l.map lam Step.abs,r.map lam Step.abs⟩
  | app _ _ a b =>
    have lift {f g u w} (l : Path f g) (r : Path u w) : Path (f ⬝ u) (g ⬝ w) :=
      (l.map (· ⬝ u) (fun x => .app x (stay _))).cat
        (r.map (g ⬝ ·) (fun y => .app (stay _) y))
    obtain ⟨_,l,r⟩ := a
    obtain ⟨_,u,w⟩ := b
    exact ⟨_,lift l u,lift r w⟩

theorem unique {p q} (a : Normal p) (b : EtaFree p) (c : Normal q) (d : EtaFree q)
    (e : p ≃ₑ q) : p = q := by
  have fixedStep {x y} (s : Step x y) (n : Normal x) (f : EtaFree x) : y = x := by
    induction s with
    | var => rfl
    | app _ _ l r => rw [l n.2.1 f.1,r n.2.2 f.2]
    | abs _ u => rw [u n f.1]
    | beta => exact (n.1 _ rfl).elim
    | eta => exact (f.2 _ rfl).elim
  have fixedPath {x y} (s : Path x y) (n : Normal x) (f : EtaFree x) : y = x := by
    induction s with
    | nil => rfl
    | more z _ ih => cases fixedStep z n f; exact ih n f
  obtain ⟨_,l,r⟩ := join e
  exact (fixedPath l a b).symm.trans (fixedPath r c d)

theorem distinct : ¬ (konst ≃ₑ second) := by
  intro h
  have no := unique (p:=konst) (q:=second) trivial (by simp [konst])
    trivial (by simp [second]) h
  contradiction
```

## Contract only inside the stripped body

A β-normal η redex has a neutral operator. Contracting it preserves
β-normality. The function below leaves the indicated prefix outside its input.

```lean
def contract (p : T) : T :=
  match p with
  | ap f (v 0) => if wk (ren (· - 1) f) = f then ren (· - 1) f else lam p
  | _ => lam p

def short : T → T
  | v i => v i
  | ap p q => ap (short p) (short q)
  | lam p => contract (short p)

theorem shortHead {p} (h : Head p) : Head (short p) := by
  cases p <;> simp_all [Head,short]

theorem contractLaw {p m} (h : Scope (m+1) p) (n : Normal p) (e : EtaFree p) :
    Scope m (contract p) ∧ Normal (contract p) ∧ EtaFree (contract p) ∧
      lam p ≃ₑ contract p := by
  by_cases ex : ∃ f, p = wk f ⬝ v 0
  · obtain ⟨f,rfl⟩ := ex
    have back : ren (· - 1) (wk f) = f := by
      rw [wk,renRen]
      exact Observe.renSame (by intros; omega)
    rw [contract,back,if_pos rfl]
    refine ⟨?_,?_,?_,.eta _⟩
    · rw [← dropWk ident f]
      apply scopeSub h.1
      intro i hi
      cases i <;> simp [one,ident] <;> omega
    · simpa only [back] using renNormal n.2.1 (· - 1)
    · simpa only [back] using Observe.freeRen e.1 (· - 1)
  · have same : contract p = lam p := by
      unfold contract
      split
      · split
        · rename_i a
          exact (ex ⟨_,by rw [a]⟩).elim
        · rfl
      · rfl
    rw [same]
    exact ⟨h,n,⟨e,fun f w => ex ⟨f,w⟩⟩,.refl _⟩

theorem shortLaw {p m} (h : Scope m p) (n : Normal p) :
    Scope m (short p) ∧ Normal (short p) ∧ EtaFree (short p) ∧ p ≃ₑ short p := by
  induction p generalizing m with
  | v i => exact ⟨h,trivial,trivial,.refl _⟩
  | ap f a l r =>
    obtain ⟨c,d,e,u⟩ := l h.1 n.2.1
    obtain ⟨j,k,t,w⟩ := r h.2 n.2.2
    exact ⟨⟨c,j⟩,⟨shortHead n.1,d,k⟩,⟨e,t⟩,u.app w⟩
  | lam p ih =>
    obtain ⟨a,b,c,d⟩ := ih h n
    obtain ⟨u,w,x,y⟩ := contractLaw a b c
    exact ⟨u,w,x,d.abs.trans y⟩

theorem cleanBody {m p} (h : Input m p) : Diagram.CleanBody m (short p) ∧ p ≃ₑ short p := by
  obtain ⟨a,b,c,d⟩ := shortLaw h.1 h.2.2
  exact ⟨⟨⟨a,shortHead h.2.1,b⟩,c⟩,d⟩
```

## Separate states even modulo βη

The construction below follows [Machine.realize](../Machine.lean) and
[Graph.model](../Realize.lean). Their stated β-injectivity would be too
weak. Here we keep the classifier from the proof. Given two distinct states,
it returns the two different projections. The transitions still use β alone.

```lean
open Machine Observe Graph

theorem separatedStates (n : Nat) (next : Nat → T → Nat) :
    ∃ s : Env, (∀ i, i < n → Closed (s i)) ∧
      (∀ i j, i < n → j < n → s i ≃ₑ s j → i = j) ∧ Implements n next s := by
  classical
  let k := space n n
  let dest (i : Nat) (t : T) := if Scope n t ∧ next i t < n then next i t else n
  have bound (i t) : dest i t ≤ n := by unfold dest; split <;> omega
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice fun i =>
    discriminate n n n k (Nat.le_refl _) (fun t => markers (n+1) (dest i t))
      (fun t => selectorClosed (Nat.lt_succ_of_le (bound i t)))
  let s := state n k c
  have read {i t x} (hi : i < n) (f : Family n k n n t x) :
      s i ⬝ x ≈β if dest i t < n then s (dest i t) else passive n k i ⬝ x :=
    jump hi (hc i).1 ((hc i).2 _ _ f) (bound _ _)
  have bare (i) (hi : i < n+2) (j) (l : n ≤ j) (u : j < n+2) :
      s i ⬝ passive n k j ≈β passive n k i ⬝ passive n k j := by
    by_cases a : i < n
    · have f : Family n k n n (v j) (passive n k j) :=
        ⟨trivial,trivial,Nat.zero_le _,Nat.zero_le _,.atom _ _ u (fun _ _ _ => .refl _)⟩
      have d : dest i (v j) = n := if_neg (fun g => Nat.not_lt_of_ge l g.1)
      simpa only [d,if_neg (Nat.lt_irrefl n)] using read a f
    · rw [show s i = passive n k i from spare (by omega)]
      exact .refl _
  have view (t) (ht : Pattern n 0 t) (e : depth t ≤ n) : Family n k n n t (sub s t) := by
    refine ⟨ht.2.1,ht.2.2.1,Nat.le_trans (bounded _).1 e,e,?_⟩
    apply ground ht (fun _ l _ => spare l) bare
    intro i hi u hu nf ef out seen
    have de : depth u ≤ n := by omega
    have f : Family n k n n u (sub s u) := ⟨nf,ef,Nat.le_trans (bounded _).1 de,de,seen⟩
    have d : dest i u = n := if_neg (fun g => out g.1)
    simpa only [d,if_neg (Nat.lt_irrefl n)] using read hi f
  refine ⟨s,fun i hi => statesClosed (fun j => (hc j).1) (by omega),?_,?_⟩
  · intro i j hi hj e
    have atom (l) (hl : l < n) : Family n k 0 0 (v l) (s l) := by
      have u : l < n+2 := by omega
      exact ⟨trivial,trivial,Nat.le_refl _,Nat.le_refl _,.atom _ _ u (bare _ u)⟩
    apply Classical.byContradiction
    intro ne
    obtain ⟨p,_,law⟩ := discriminate n 0 0 k (Nat.zero_le _)
      (fun t => if t = v i then konst else second)
      (by intro t; split <;> simp [Closed,konst,second])
    have left : p ⬝ s i ≈β konst := by simpa using law _ _ (atom i hi)
    have right : p ⬝ s j ≈β second := by
      simpa only [v.injEq,if_neg (Ne.symm ne)] using law _ _ (atom j hj)
    exact distinct ((Eqv.sides (.beta left) (.beta right)).mp ((Eqv.refl p).app e))
  · intro i hi t ht e l
    have d : dest i t = next i t := if_pos ⟨by simpa only [Nat.zero_add] using ht.1,l⟩
    simpa only [d,if_pos l] using read hi (view t ht e)

theorem separatedModel {es c} (ok : Good es) (h : Consistent es c) (l : Nat) :
    ∃ s : Env, Holds es s ∧ (∀ i, i < l → Closed (s i)) ∧
      ∀ i j, i < l → j < l → (s i ≃ₑ s j → c i = c j) ∧ (c i = c j → s i ≈β s j) := by
  obtain ⟨f,edge⟩ := extensionTable h
  obtain ⟨b,all⟩ := capacity es c
  obtain ⟨k,bound⟩ := finiteBound l c
  let n := b+k+1
  obtain ⟨s,cl,inj,run⟩ := separatedStates n f
  have low (i) (hi : i < l) : c i < n := Nat.lt_of_le_of_lt (bound i hi) (by unfold n; omega)
  refine ⟨fun i => s (c i),?_,fun i hi => cl _ (low i hi),?_⟩
  · intro e he
    obtain ⟨src,dst,sc,dp⟩ := all n (by unfold n; omega) e he
    obtain ⟨nf,ef,sh⟩ := ok e he
    have pat : Pattern n 0 (ren c e.arg) :=
      ⟨by simpa using sc,renNormal nf _,freeRen ef _,shapeRen sh (by simp)⟩
    have y := run _ src _ pat dp (by rw [edge e he]; exact dst)
    rw [edge e he,subRen] at y
    exact y
  · intro i j hi hj
    change (s (c i) ≃ₑ s (c j) → _) ∧ (_ → s (c i) ≈β s (c j))
    exact ⟨inj _ _ (low i hi) (low j hj),fun eq => by rw [eq]; exact .refl _⟩


/-- Choose a number for each βη class. The probe never computes this function. -/
noncomputable def reprTerm (x : T) :=
  Classical.choose (show ∃ y, x ≃ₑ y from ⟨x,.refl _⟩)

theorem reprLaw (x : T) : x ≃ₑ reprTerm x :=
  Classical.choose_spec (show ∃ y, x ≃ₑ y from ⟨x,.refl _⟩)

theorem reprSame {x y} (h : x ≃ₑ y) : reprTerm x = reprTerm y := by
  have j : Eqv x = Eqv y := by
    funext t
    exact propext ⟨fun a => h.symm.trans a,fun a => h.trans a⟩
  unfold reprTerm
  congr

noncomputable def colour (a : Env) (i : Nat) := Diagram.number (reprTerm (a i))

theorem colourLaw {a i j} : colour a i = colour a j ↔ a i ≃ₑ a j := by
  constructor
  · intro h
    exact (Eqv.sides (reprLaw _) (reprLaw _)).mpr
      (by rw [Diagram.numberInj h]; exact .refl _)
  · intro h
    exact congrArg Diagram.number (reprSame h)

theorem equalArgs {a t u} (h : ren (colour a) t = ren (colour a) u) :
    sub a t ≃ₑ sub a u := by
  classical
  let decode (i) := if h : ∃ t, Diagram.number t = i then Classical.choose h else ident
  have law (i) : a i ≃ₑ decode (colour a i) := by
    have ex : ∃ t, Diagram.number t = colour a i := ⟨_,rfl⟩
    have eq : Classical.choose ex = reprTerm (a i) :=
      Diagram.numberInj (Classical.choose_spec ex)
    simp only [decode,dif_pos ex,eq]
    exact reprLaw _
  have same := congrArg (sub decode) h
  rw [subRen,subRen] at same
  apply (Eqv.sides (equivSub law t) (equivSub law u)).mpr
  rw [same]
  exact .refl _

theorem consistent {es s} (h : Holds es s) : Consistent es (colour s) := by
  intro e he f hf src arg
  apply colourLaw.mpr
  exact (Eqv.sides (.beta (h e he)) (.beta (h f hf))).mp
    ((colourLaw.mp src).app (equalArgs arg))

/-- Close any finite list of clean bodies. A true comparison on the new
tuple already holds by β. A false comparison fails even with η. -/
theorem finiteClean {m} (ts : List T) (ok : ∀ p ∈ ts, Diagram.CleanBody m p) (a : Env) :
    ∃ b : Env, (∀ i, i < m → Closed (b i)) ∧ ∀ p ∈ ts, ∀ q ∈ ts,
      (sub a p ≃ₑ sub a q → sub b p ≈β sub b q) ∧
      (sub b p ≃ₑ sub b q → sub a p ≃ₑ sub a q) := by
  let es := ts.flatMap edges
  let s := fun i => sub a (originalTerm i)
  have valid (e) (he : e ∈ es) : Edge.Good e ∧ Edge.Holds e originalTerm := by
    obtain ⟨t,ht,z⟩ := List.mem_flatMap.mp he
    have j := checked (d:=0) (ok t ht).1.2.2 (ok t ht).2
    exact ⟨j.good e z,j.literal e z⟩
  have good : Good es := fun e he => (valid e he).1
  have holds : Holds es s := Holds.inst (s:=originalTerm) (fun e he => (valid e he).2) a
  obtain ⟨k,bound⟩ := Diagram.common (F:=fun t n => root t < n)
    ts (fun t _ => ⟨root t+1,fun _ h => h⟩)
  let l := k + 3*m + 1
  obtain ⟨b,run,cl,inj⟩ := separatedModel good (consistent holds) l
  have low := bound l (by unfold l; omega)
  have replay (p) (hp : p ∈ ts) : sub (inputs b) p ≈β b (root p) :=
    rootReplay (ok p hp).1.2 (ok p hp).2
      (fun e he => run e (List.mem_flatMap.mpr ⟨p,hp,he⟩))
  have src (p) (hp : p ∈ ts) : s (root p) = sub a p := by
    rw [show s (root p) = sub a (originalTerm (root p)) from rfl,
      rootOriginal (ok p hp).1.2 (ok p hp).2]
  refine ⟨inputs b,fun i hi => cl (Diagram.number (v i)) (by simp only [l,Diagram.number]; omega),?_⟩
  intro p hp q hq
  have eq := @colourLaw s (root p) (root q)
  rw [src p hp,src q hq] at eq
  constructor
  · intro h
    apply (changeSides (replay p hp) (replay q hq)).mpr
    exact (inj _ _ (low p hp) (low q hq)).2 (eq.mpr h)
  · intro h
    exact eq.mp ((inj _ _ (low p hp) (low q hq)).1
      ((Eqv.sides (.beta (replay p hp)) (.beta (replay q hq))).mp h))
```

## Closed probes and the ordered classification

The normalised code here is the repository's β-normal deed. We do not
recount the prefix as part of encoding. For a given prefix, changing both
terms by βη conversion inside the code cannot change the answer.

```lean
theorem finite {m} (ts : List T) (ok : ∀ p ∈ ts, Input m p) (a : Env) :
    ∃ b : Env, (∀ i, i < m → Closed (b i)) ∧ ∀ p ∈ ts, ∀ q ∈ ts,
      (sub b p ≃ₑ sub b q ↔ sub a p ≃ₑ sub a q) := by
  have clean : ∀ t ∈ ts.map short, Diagram.CleanBody m t := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact (cleanBody (ok p hp)).1
  obtain ⟨b,cl,eq⟩ := finiteClean _ clean a
  refine ⟨b,cl,?_⟩
  intro p hp q hq
  have j := eq _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq)
  have ep := (cleanBody (ok p hp)).2
  have eq' := (cleanBody (ok q hq)).2
  rw [Eqv.sides (ep.inst b) (eq'.inst b),Eqv.sides (ep.inst a) (eq'.inst a)]
  exact ⟨j.2,fun h => .beta (j.1 h)⟩

def Sol (f g x : T) := f ⬝ x ≃ₑ g ⬝ x

theorem atRow (n p q x) :
    Sol (wrap (n+1) p) (wrap (n+1) q) x ↔ sub (row n x) p ≃ₑ sub (row n x) q :=
  (Eqv.sides (.beta (residual ..)) (.beta (residual ..))).trans (wrapIff ..)

theorem read {m c p q s a} (hc : Markers m c) (hp : Input m p) (hq : Input m q)
    (h : Reads m c s a) :
    Sol (normalized c p) (normalized c q) s ↔ sub a p ≃ₑ sub a q :=
  Eqv.sides (.beta (((normalize hp hc).1.symm.app (.refl _)).trans (readBody hp.1 h)))
    (.beta (((normalize hq hc).1.symm.app (.refl _)).trans (readBody hq.1 h)))

/-- A generic open probe can retain x. -/
theorem generic {n c} (hc : Markers (n+1) c) (x) :
    ∃ s, Reads (n+1) c s (row n x) ∧ ∀ p q, Input (n+1) p → Input (n+1) q →
      (Sol (normalized c p) (normalized c q) s ↔ Sol (wrap (n+1) p) (wrap (n+1) q) x) := by
  obtain ⟨d,_,r⟩ := decoder hc
  exact ⟨_,viaReads r _,fun _ _ hp hq =>
    (read hc hp hq (viaReads r _)).trans (atRow ..).symm⟩

/-- In the closed probe, even slot one may change. The entire finite
list is given before the probe is chosen. -/
theorem profile {n c} (hc : Markers (n+1) c) (ts : List T)
    (ok : ∀ p ∈ ts, Input (n+1) p) (x : T) :
    ∃ s, Closed s ∧ ∀ p ∈ ts, ∀ q ∈ ts,
      (Sol (normalized c p) (normalized c q) s ↔ Sol (wrap (n+1) p) (wrap (n+1) q) x) := by
  obtain ⟨b,cl,eq⟩ := finite ts ok (row n x)
  obtain ⟨d,cd,r⟩ := decoder hc
  refine ⟨_,viaScope cd (tableScope cl),?_⟩
  intro p hp q hq
  exact (read hc (ok p hp) (ok q hq) (viaReads r b)).trans
    ((eq p hp q hq).trans (atRow ..).symm)

def Incl (c : Env) (p q u w : T) :=
  ∀ s, Closed s → Sol (normalized c p) (normalized c q) s →
    Sol (normalized c u) (normalized c w) s

theorem inclusion {n c p q u w} (hc : Markers (n+1) c)
    (hp : Input (n+1) p) (hq : Input (n+1) q)
    (hu : Input (n+1) u) (hw : Input (n+1) w)
    (h : Incl c p q u w) (x : T) :
    Sol (wrap (n+1) p) (wrap (n+1) q) x → Sol (wrap (n+1) u) (wrap (n+1) w) x := by
  have ok : ∀ t ∈ [p,q,u,w], Input (n+1) t := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl|rfl) <;> assumption
  obtain ⟨s,cl,e⟩ := profile hc _ ok x
  exact fun g => (e u (by simp) w (by simp)).mp
    (h s cl ((e p (by simp) q (by simp)).mpr g))

open Arities

/-- m and n count tail binders. c 0 is the first source marker on both sides. -/
def Determines (P : Nat → T → Prop) (m n : Nat) (c : Env) : Prop :=
  ∀ p q u w, P (m+1) p → P (n+1) q → P (m+1) u → P (n+1) w →
    (∀ s, Closed s →
      (Sol (normalized (slots m c) p) (normalized (slots n c) q) s ↔
       Sol (normalized (slots m c) u) (normalized (slots n c) w) s)) →
    ∀ x, Closed x → (Sol (wrap (m+1) p) (wrap (n+1) q) x ↔
      Sol (wrap (m+1) u) (wrap (n+1) w) x)

theorem different {m n} (ne : m ≠ n) :
    ¬ Sol (wrap (m+1) (firstBody m)) (wrap (n+1) (firstBody n)) selfLambda := by
  intro e
  have l := (Eqv.sides (.beta (residual m _ _)) (.beta (residual n _ _))).mp e
  simp only [firstBody,sub,first selfLambdaClosed] at l
  have nf (k) : Normal (wrap k selfLambda) := by
    induction k with
    | zero => exact selfLambdaNormal
    | succ _ ih => exact ih
  have ef (k) : EtaFree (wrap k selfLambda) := by
    apply (Universal.countZero _).mp
    rw [Universal.countWrap (t:=selfLambda) (by rfl)]
    rfl
  have height (k) : ht (wrap k selfLambda) = ht selfLambda + k := by
    induction k <;> simp_all only [wrap,ht,Nat.add_zero,Nat.add_succ]
  have same := congrArg ht (unique (nf m) (ef m) (nf n) (ef n) l)
  rw [height,height] at same
  omega

theorem necessary {m n c} (h : Determines Diagram.CleanInput m n c) : m = n := by
  have j := h (firstBody m) (firstBody n) (duplicateBody m) (duplicateBody n)
    ⟨firstInput _,firstEtaFree _⟩ ⟨firstInput _,firstEtaFree _⟩
    ⟨duplicateInput _,duplicateEtaFree _⟩ ⟨duplicateInput _,duplicateEtaFree _⟩
    (fun s _ => iff_of_true (.beta (agreeEverywhere m n c s).1)
      (.beta (agreeEverywhere m n c s).2)) selfLambda selfLambdaClosed
  exact Classical.byContradiction fun ne =>
    different ne (j.mpr (.beta (duplicateOriginalSolves m n)))

theorem classification {m n c} (hc : Markers (m+1) (slots m c)) :
    Determines Input m n c ↔ m = n := by
  constructor
  · intro d
    exact necessary (m:=m) (n:=n) (c:=c) fun p q u w a b f g =>
      d p q u w a.1 b.1 f.1 g.1
  · rintro rfl p q u w a b f g j x _
    exact ⟨inclusion hc a b f g (fun s cs => (j s cs).mp) x,
      inclusion hc f g a b (fun s cs => (j s cs).mpr) x⟩

theorem canonical {m n c} (hc : Markers (m+1) (slots m c)) :
    Determines Diagram.CleanInput m n c ↔ m = n :=
  ⟨necessary,fun eq p q u w a b f g =>
    (classification hc).mpr eq p q u w a.1 b.1 f.1 g.1⟩
```

## Decide inclusion of the complete closed encoded sets

True comparisons from a given βη assignment can be replayed in β on
the shortened bodies. For the converse, solve the β graph on separated
states. This decides an implication with four bodies as input, without
testing conversion of a given candidate.

```lean
theorem readAny {m c p q} (hc : Markers m c) (hp : Input m p) (hq : Input m q) (s) :
    Sol (normalized c p) (normalized c q) s ↔
      sub (fun i => s ⬝ c i) p ≃ₑ sub (fun i => s ⬝ c i) q :=
  read hc hp hq (fun _ _ => .refl _)

theorem transferGraph {m p q u w}
    (a : Diagram.CleanBody m p) (b : Diagram.CleanBody m q)
    (f : Diagram.CleanBody m u) (g : Diagram.CleanBody m w)
    (h : includes p q u w = true) (s : Env) :
    sub s p ≃ₑ sub s q → sub s u ≃ₑ sub s w := by
  have good : ∀ t ∈ [p,q,u,w], Diagram.CleanBody m t := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl|rfl) <;> assumption
  obtain ⟨v,_,e⟩ := finiteClean _ good s
  have eq := of_decide_eq_true h
  intro k
  exact (e u (by simp) w (by simp)).2
    (.beta (Graph.sound a b f g (constraints ..) eq v ((e p (by simp) q (by simp)).1 k)))

theorem graphComplete {m c p q u w} (hc : Markers m c)
    (a : Diagram.CleanBody m p) (b : Diagram.CleanBody m q)
    (f : Diagram.CleanBody m u) (g : Diagram.CleanBody m w)
    (incl : Incl c p q u w) : includes p q u w = true := by
  let l := root p + root q + root u + root w + 3*m + 1
  have ok := (graphGood (normalClean a) (normalClean b) (normalClean f) (normalClean g)).1
  obtain ⟨s,run,cl,inj⟩ := separatedModel ok (close_consistent _ (root p) (root q)) l
  obtain ⟨x,y⟩ := splitHolds run
  have cs : ∀ i, i < m → Closed (inputs s i) := by
    intro i hi
    exact cl (Diagram.number (v i)) (by simp only [Diagram.number,l]; omega)
  have yes := (inj (root p) (root q) (by unfold l; omega)
    (by unfold l; omega)).2 (close_eq ..)
  have cond := (changeSides (rootReplay a.1.2 a.2 (splitHolds x).1)
    (rootReplay b.1.2 b.2 (splitHolds x).2)).mpr yes
  obtain ⟨d,cd,r⟩ := decoder hc
  have t := viaReads r (inputs s)
  have good := (read hc f.1 g.1 t).mp (incl _ (viaScope cd (tableScope cs))
    ((read hc a.1 b.1 t).mpr (.beta cond)))
  have out := (Eqv.sides (.beta (rootReplay f.1.2 f.2 (splitHolds y).1))
    (.beta (rootReplay g.1.2 g.2 (splitHolds y).2))).mp good
  exact decide_eq_true ((inj _ _ (by unfold l; omega) (by unfold l; omega)).1 out)

def test (p q u w : T) := includes (short p) (short q) (short u) (short w)

theorem test_iff {m c p q u w} (hc : Markers m c)
    (a : Input m p) (b : Input m q) (f : Input m u) (g : Input m w) :
    test p q u w = true ↔ Incl c p q u w := by
  obtain ⟨a',pa⟩ := cleanBody a
  obtain ⟨b',qb⟩ := cleanBody b
  obtain ⟨f',uf⟩ := cleanBody f
  obtain ⟨g',wg⟩ := cleanBody g
  have norm {t} (e : t ≃ₑ short t) (s) :
      normalized c t ⬝ s ≃ₑ normalized c (short t) ⬝ s :=
    (e.inst (tapped c)).abs.app (.refl _)
  constructor
  · intro h s _ j
    have y := (Eqv.sides (norm pa s) (norm qb s)).mp j
    exact (Eqv.sides (norm uf s) (norm wg s)).mpr ((readAny hc f'.1 g'.1 s).mpr
      (transferGraph a' b' f' g' h _ ((readAny hc a'.1 b'.1 s).mp y)))
  · intro h
    apply graphComplete hc a' b' f' g'
    exact fun s cs j => (Eqv.sides (norm uf s) (norm wg s)).mp
      (h s cs ((Eqv.sides (norm pa s) (norm qb s)).mpr j))

theorem controls :
    let p := v 1 ⬝ v 0
    let q := v 1 ⬝ eta (v 0)
    test (v 0) (v 0) p q = true ∧ test (v 0) (v 0) (v 0) (v 1) = false := by decide
```

## Fixed arities and collisions

A decoder reads a common number of arguments. Comparing different lengths
amounts to padding the shorter body first.

```lean
theorem fixedCode {m c p q} (hc : Markers m c) :
    code m c (wrap m p) ≃ₑ code m c (wrap m q) ↔ p ≃ₑ q := by
  constructor
  · intro h
    obtain ⟨d,_,r⟩ := decoder hc
    have k := (h.inst (fun i => v (i+m))).app (.refl (readProbe m d))
    have e := (wrapIff m _ _).mpr k
    exact (wrapIff m _ _).mp ((Eqv.sides (.beta (readoutLeftInverse hc.closed r p))
      (.beta (readoutLeftInverse hc.closed r q))).mp e)
  · intro h
    have appFeed (n) {f g} (z : f ≃ₑ g) (a) : feed n f a ≃ₑ feed n g a := by
      induction n generalizing f g with
      | zero => exact z
      | succ _ ih => exact ih (z.app (.refl _))
    exact .abs (appFeed _ (((wrapIff m p q).mpr h).rename Nat.succ) _)

theorem padded {m k c p q} (hc : Markers (m+k) c) :
    code m (shortMarkers k c) (wrap m p) ≃ₑ code (m+k) c (wrap (m+k) q) ↔
    ren (fun i => i+k) p ≃ₑ q :=
  (Eqv.sides (.beta (paddedCode m k c p)) (.refl _)).trans (fixedCode hc)

theorem arityNotInvariant {c} (hc : Markers 2 c) :
    ident ≃ₑ wrap 2 (v 1 ⬝ v 0) ∧
    ¬ (code 1 (shortMarkers 1 c) ident ≃ₑ code 2 c (wrap 2 (v 1 ⬝ v 0))) := by
  refine ⟨(Eqv.eta (v 0)).symm.abs,?_⟩
  intro eq
  have j := (padded (m:=1) (k:=1) (p:=v 0) (q:=v 1 ⬝ v 0) hc).mp eq
  have bad := unique (p:=v 1) (q:=v 1 ⬝ v 0) trivial trivial
    (by simp [Head]) (by simp) j
  contradiction
```

## Why the first reading may have to change

Only this application takes Plotkin's ω-incompleteness pair as a hypothesis.
Cancel the fresh head by a common reduct. No cancellation at an arbitrary
closed second entry is used.

```lean
theorem Step.eqv {p q} (h : Step p q) : p ≃ₑ q := by
  induction h with
  | var => exact .refl _
  | app _ _ l r => exact .app l r
  | abs _ b => exact .abs b
  | eta _ b => exact (.eta _ : Eqv _ _).trans b
  | beta _ _ b a =>
    exact (b.abs.app a).trans (.beta (Par.beta (idle _) (idle _)).conv)

theorem Path.eqv {p q} (h : Path p q) : p ≃ₑ q := by
  induction h with
  | nil => exact .refl _
  | more z _ ih => exact z.eqv.trans ih

theorem cancelVar {x y} (e : v 0 ⬝ x ≃ₑ v 0 ⬝ y) : x ≃ₑ y := by
  have peel {p z} (h : Path p z) : ∀ t, p = v 0 ⬝ t → ∃ u, z = v 0 ⬝ u ∧ Path t u := by
    induction h with
    | nil => rintro _ rfl; exact ⟨_,rfl,.nil⟩
    | more a _ ih =>
      rintro t rfl
      cases a with
      | app f b =>
        cases f
        obtain ⟨_,g,k⟩ := ih _ rfl
        exact ⟨_,g,.more b k⟩
  obtain ⟨_,l,r⟩ := join e
  obtain ⟨_,rfl,u⟩ := peel l x rfl
  obtain ⟨_,eq,w⟩ := peel r y rfl
  cases eq
  exact u.eqv.trans w.eqv.symm

theorem fixedFirst {p q} (cp : Closed p) (cq : Closed q)
    (all : ∀ z, Closed z → p ⬝ z ≃ₑ q ⬝ z) (diff : ¬ p ≃ₑ q) :
    let left := Slice.body konst
    let right := Slice.body second
    let x := pair p q
    Diagram.CleanInput 2 left ∧ Diagram.CleanInput 2 right ∧ Closed x ∧
    ¬ Sol (wrap 2 left) (wrap 2 right) x ∧ ∀ c, Markers 2 c →
      (∃ s, Closed s ∧ s ⬝ c 1 ≃ₑ x) ∧
      (∀ s, Closed s → s ⬝ c 1 ≃ₑ x → Sol (normalized c left) (normalized c right) s) ∧
      ∃ s, Closed s ∧ ¬ Sol (normalized c left) (normalized c right) s := by
  obtain ⟨⟨a,b⟩,⟨f,g⟩⟩ := Slice.valid
  have cl : Closed (pair p q) := pairScope cp cq
  have cmp {s : Env} (h : s 1 ≃ₑ pair p q) :
      sub s (Slice.body konst) ≃ₑ sub s (Slice.body second) ↔
        s 0 ⬝ (p ⬝ s 0) ≃ₑ s 0 ⬝ (q ⬝ s 0) := by
    have l := (h.app (.refl konst)).trans (.beta (firstOf p q))
    have r := (h.app (.refl second)).trans (.beta (secondOf p q))
    exact Eqv.sides ((Eqv.refl _).app (l.app (.refl _)))
      ((Eqv.refl _).app (r.app (.refl _)))
  have no : ¬ Sol (wrap 2 (Slice.body konst)) (wrap 2 (Slice.body second)) (pair p q) := by
    intro e
    have k := (atRow 1 _ _ _).mp e
    have z := (cmp (s:=row 1 (pair p q)) (by rw [first cl]; exact .refl _)).mp k
    have j : p ⬝ v 0 ≃ₑ q ⬝ v 0 := cancelVar z
    apply diff
    apply (Eqv.eta p).symm.trans
    apply Eqv.trans _ (Eqv.eta q)
    unfold eta wk
    rw [fixedRen cp,fixedRen cq]
    exact j.abs
  refine ⟨⟨a,b⟩,⟨f,g⟩,cl,no,?_⟩
  intro c hc
  refine ⟨⟨lam (pair p q),bigger cl _,?_⟩,?_,?_⟩
  · apply Eqv.beta
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed cl]; exact .refl _
  · intro s cs k
    exact (readAny hc a f s).mpr ((cmp (s:=fun i => s ⬝ c i) k).mpr
      ((Eqv.refl _).app (all _ ⟨cs,hc.closed _ (by decide)⟩)))
  · have ok : ∀ t ∈ [Slice.body konst,Slice.body second], Input 2 t := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl|rfl) <;> assumption
    obtain ⟨s,cs,j⟩ := profile hc _ ok (pair p q)
    exact ⟨s,cs,fun e => no ((j _ (by simp) _ (by simp)).mp e)⟩

end FrontierResearch.BetaEta
```
