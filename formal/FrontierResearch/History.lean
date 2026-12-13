import FrontierResearch.Commands

/-! A syntax-directed interpretation of finite snapshots of the three
recursive commands. Values keep the distinction between local and
external variables. -/
namespace FrontierResearch.Commands
open T Budget Trace Diagram Observe Universal
local infixl:72 " ⬝ " => T.ap

/-- A weight acts on arbitrary integer tests. -/
abbrev Weight := (T → Int) → Int
def unit (x : T) : Weight := fun f => f x
def plus (a b : Weight) : Weight := fun f => a f + b f
def change (r : Nat → Nat) (a : Weight) : Weight := fun f => a (fun x => f (ren r x))

theorem units {p q} (h : unit p = unit q) : p = q := by
  have j := congrFun h (fun t => if t = p then (1 : Int) else 0)
  by_cases e : q = p
  · exact e.symm
  · simp [unit,e] at j

/-- Heights inside the interpretation count the surrounding *local*
binders. The remaining indices name terms up to beta equality. -/
def label (d i : Nat) := v (i+d)
def debt (ν : Nat → Nat) (d : Nat) : Nat → Weight
  | 0 => fun _ => 0
  | i+1 => fun f => -f (label d (ν i))

inductive Apply (d : Nat) : T → T → T → Prop where
  | keep : (∀ i, p = v i → d ≤ i → Local d q) → Apply d p q (p ⬝ q)
  | merge : Apply d (label d i) (ren (· + d) t) (label d (transition i t))

theorem lowerUnique {t u : T} {d : Nat} (h : ren (· + d) t = ren (· + d) u) : t = u := by
  have a := congrArg (ren (· - d)) h
  simp only [renRen,Nat.add_sub_cancel] at a
  simpa only [renSame (t:=t) (r:=fun i => i) (by intros; rfl),
    renSame (t:=u) (r:=fun i => i) (by intros; rfl)] using a

theorem noLocal (d t) : ¬ Local d (ren (· + d) t) := by
  rintro ⟨i,l,h⟩
  obtain ⟨_,_,rfl⟩ := occPre h
  omega

theorem Apply.unique {d p q x y} (a : Apply d p q x) (b : Apply d p q y) : x = y := by
  cases a with
  | keep h =>
    cases b with
    | keep => rfl
    | merge => exact (noLocal _ _ (h _ rfl (by omega))).elim
  | @merge i t =>
    generalize e : label d i = p at b
    generalize j : ren (· + d) t = q at b
    cases b with
    | keep h => exact (noLocal d t (j.symm ▸ h _ e.symm (by omega))).elim
    | merge =>
      have k := Nat.add_right_cancel (v.inj e)
      rw [k,lowerUnique j]

structure Emb (d e : Nat) (r : Nat → Nat) : Prop where
  low : ∀ i, i < d → r i < e
  high : ∀ i, r (i+d) = i+e

theorem Emb.more {d e r} (a : Emb d e r) : Emb (d+1) (e+1) (up r) := by
  constructor
  · intro i h
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (a.low _ (Nat.lt_of_succ_lt_succ h))
  · intro i
    change r (i+d) + 1 = _
    rw [a.high, Nat.add_assoc]

theorem Emb.letter {d e r} (a : Emb d e r) (i) : ren r (label d i) = label e i :=
  congrArg v (a.high i)

theorem Apply.rename {d e r p q x} (a : Apply d p q x) (h : Emb d e r) :
    Apply e (ren r p) (ren r q) (ren r x) := by
  cases a with
  | @keep p q g =>
    apply Apply.keep
    intro i u l
    cases p with
    | ap | lam => contradiction
    | v j =>
      have eq : r j = i := v.inj u
      have w : d ≤ j := Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge l (eq ▸ h.low j lt)
      obtain ⟨k,l,o⟩ := g j rfl w
      exact ⟨_,h.low k l,occRen _ o⟩
  | merge =>
    rw [h.letter,renRen,h.letter]
    simp only [h.high]
    exact .merge

/-- A passive head is a variable with zero or more arguments. -/
@[simp] def Passive : T → Prop
  | v _ => True
  | lam _ => False
  | ap f _ => Passive f

theorem passiveRen {p} (h : Passive p) (r) : Passive (ren r p) := by
  induction p <;> simp_all

inductive Kind | term | datum | history

structure Context where
  abc : Alphabet
  residual : Nat
  stream : Nat → Nat

/-- An atom carries a closed representative. Reduction of the representative
inside the atom cannot change its name. -/
noncomputable def meaning (c : Context) (p : T) := name (feed c.residual p v)

inductive Has (c : Context) : Nat → Kind → T → Weight → Prop where
  | var : i < d → Has c d .term (v i) (unit (v i))
  | app : Passive p → Has c d .term p (unit x) → Has c d .term q (unit y) →
      Has c d .term (p ⬝ q) (unit (x ⬝ y))
  | abs : EtaFree (lam x) → Has c (d+1) .term p (unit x) →
      Has c d .term (lam p) (unit (lam x))
  | eta : Has c (d+1) .term p (unit (wk x ⬝ v 0)) → Has c d .term (lam p) (unit x)
  | w : Has c d .history h (unit x) → Has c d .term (W c.abc h) (unit x)
  | atom : Closed p → q ≈β p → Has c d .datum (atom q) (unit (label d (meaning c p)))
  | key : Has c d .history h (unit x) → Has c d .term q (unit y) → Apply d x y z →
      Has c d .datum (key h q) (unit z)
  | f : Has c d .datum x (unit u) → Has c d .history z a →
      Has c d .history (F c.abc i x z) (plus (unit u) a)
  | g : Has c d .history (G c.abc i) (debt c.stream d i)
  | pair : Has c d .history x a → Has c d .history y b →
      Has c d .history (pair x y) (plus a b)

variable {c : Context}

theorem Has.init {d x p} (a : Has c d .datum x (unit p)) :
    Has c d .history (H c.abc 0 x) (unit p) := by
  have e : plus (unit p) (debt c.stream d 0) = unit p := by
    funext f; simp [plus,debt]
  rw [← e]
  exact .f a .g

theorem Has.rename {d e r k t a} (u : Has c d k t a) (h : Emb d e r) :
    Has c e k (ren r t) (change r a) := by
  induction u generalizing r e with
  | var j => exact .var (h.low _ j)
  | app a _ _ j l => exact .app (passiveRen a _) (j h) (l h)
  | abs a _ j => exact .abs (freeRen a _) (j h.more)
  | @eta d p x _ j =>
    have z : ren (up r) (wk x) = wk (ren r x) := by rw [wk,renRen,renRen]; rfl
    have y := j h.more
    change Has c _ _ _ (unit (ren (up r) (wk x) ⬝ v 0)) at y
    rw [z] at y
    exact .eta y
  | w _ j =>
    rw [renW]
    exact .w (j h)
  | @atom p q d a b =>
    have m := b.map (ren r) (fun z => z.rename r)
    rw [fixedRen a] at m
    change Has c _ _ (Commands.atom (ren r q)) (unit (ren r (label d (meaning c p))))
    rw [h.letter]
    exact .atom a m
  | key _ _ a j l => exact .key (j h) (l h) (a.rename h)
  | f _ _ j l =>
    unfold F
    rw [renAsk _ (by decide)]
    exact .f (j h) (l h)
  | @g d i =>
    unfold G
    rw [renAsk _ (by decide)]
    have z : change r (debt c.stream d i) = debt c.stream e i := by
      funext f
      unfold Commands.change
      cases i <;> simp [debt,h.letter]
    rw [z]
    exact .g
  | pair _ _ j l => exact .pair (j h) (l h)

theorem Has.bind {d h x} (u : Has c d .history h (unit x)) :
    Has c d .term (nextW c.abc h) (unit x) := by
  have r : Emb d (d+1) Nat.succ := ⟨fun _ j => Nat.succ_lt_succ j,fun _ => rfl⟩
  apply Has.eta
  apply Has.w
  apply Has.init
  exact .key (u.rename r) (.var (Nat.zero_lt_succ _)) (.keep fun _ _ _ =>
    ⟨0,Nat.zero_lt_succ _,rfl⟩)


theorem meaningEq {p q} (h : p ≈β q) : meaning c p = meaning c q :=
  names.mpr (feedEq h (fun _ _ => .refl _))

theorem Has.unique {d k t a b} (i : Has c d k t a) (j : Has c d k t b) : a = b := by
  induction i generalizing b with
  | var => cases j; rfl
  | app h _ _ l r =>
    cases j with
    | app _ u w => rw [units (l u),units (r w)]
    | w => exact False.elim h
  | abs e _ l =>
    cases j with
    | abs _ u => rw [units (l u)]
    | eta u => exact (e.2 _ (units (l u))).elim
  | eta _ l =>
    cases j with
    | abs e u => exact (e.2 _ (units (l u)).symm).elim
    | eta u =>
      have h := (ap.inj (units (l u))).1
      rw [lowerUnique (d:=1) h]
  | w _ l =>
    cases j with
    | app h _ _ => exact False.elim h
    | w u => exact l u
  | atom _ a =>
    cases j with
    | atom _ b => rw [meaningEq (c:=c) (a.symm.trans b)]
  | key _ _ a l r =>
    cases j with
    | key u w b =>
      have e := units (l u)
      have f := units (r w)
      subst_vars
      rw [a.unique b]
  | @f d x u z a i _ _ l r =>
    generalize e : F c.abc i x z = t at j
    cases j with
    | f p q =>
      simp only [F,ask,call,ap.injEq] at e
      obtain ⟨⟨⟨⟨_,_⟩,rfl⟩,rfl⟩,_⟩ := e
      rw [l p,r q]
    | g | pair => cases e
  | @g d i =>
    generalize e : G c.abc i = t at j
    cases j with
    | g =>
      simp only [G,ask,call,ap.injEq] at e
      rw [c.abc.inj e.1.1.1.2]
    | f | pair => cases e
  | pair _ _ l r =>
    cases j with
    | pair p q => rw [l p,r q]

end FrontierResearch.Commands
