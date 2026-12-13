import FrontierResearch.FiniteMember.Pair

/-!
A second invariant for the command histories from C033. The ordinary
weight sees the original β class. An extra natural number remembers an
outer mark. A merged application resets it, but opening a state at a
local variable must preserve it. We keep the original command grammar,
parallel steps, budget, weights, embedding of indices and Apply rules.
-/
namespace FrontierResearch.FiniteMember
open T Commands Budget Trace Diagram Observe
open Rows (cancel rigidApp rigidLoop)
local infixl:72 " ⬝ " => T.ap

def packet (n k : Nat) (p : T) := tag k ⬝ wrap n p

theorem packetClosed {n p} (h : Scope n p) (k) : Closed (packet n k p) :=
  ⟨tagClosed _,(scopeWrap ..).mpr h⟩

theorem packets {n i j p q} (h : packet n i p ≈β packet n j q) :
    name p = name q ∧ i = j := by
  obtain ⟨e,w⟩ := cancel (rigidApp rigidLoop _) (rigidApp rigidLoop _) h
  have t := (cancel rigidLoop rigidLoop e).2
  have nf (k) : Normal (tower k) := by induction k <;> simp_all [tower]
  have a := congrArg lead (uniqueNF (nf _) (nf _) t)
  rw [towerLead,towerLead] at a
  exact ⟨names.mpr ((wrap_iff ..).mp w),Nat.succ.inj a⟩

/-- A variable result of Apply is the merged state. A local application
has an application result, even under a newly introduced binder. -/
def retain (z : T) (k : Nat) := match z with
  | v _ => 0
  | _ => k

theorem retainRen (r z k) : retain (ren r z) k = retain z k := by cases z <;> rfl

/-- Compared with Commands.Has, atoms carry a packet and histories sum
the marks. All stream samples will have zero mark on both sides. -/
inductive Track (c : Context) : Nat → Kind → T → Weight → Nat → Prop where
  | var : i < d → Track c d .term (v i) (unit (v i)) 0
  | app : Passive p → Track c d .term p (unit x) i → Track c d .term q (unit y) j →
      Track c d .term (p ⬝ q) (unit (x ⬝ y)) 0
  | abs : EtaFree (lam x) → Track c (d+1) .term p (unit x) i →
      Track c d .term (lam p) (unit (lam x)) 0
  | eta : Track c (d+1) .term p (unit (wk x ⬝ v 0)) i →
      Track c d .term (lam p) (unit x) i
  | w : Track c d .history h (unit x) i → Track c d .term (W c.abc h) (unit x) i
  | atom : Scope c.residual p → q ≈β packet c.residual i p →
      Track c d .datum (Commands.atom q) (unit (label d (name p))) i
  | key : Track c d .history h (unit x) i → Track c d .term q (unit y) j → Apply d x y z →
      Track c d .datum (key h q) (unit z) (retain z i)
  | f : Track c d .datum x (unit u) l → Track c d .history z a k →
      Track c d .history (F c.abc i x z) (plus (unit u) a) (l+k)
  | g : Track c d .history (G c.abc i) (debt c.stream d i) 0
  | pair : Track c d .history x a i → Track c d .history y b j →
      Track c d .history (pair x y) (plus a b) (i+j)

variable {c : Context}

theorem Track.init {d x p k} (a : Track c d .datum x (unit p) k) :
    Track c d .history (H c.abc 0 x) (unit p) k := by
  have e : plus (unit p) (debt c.stream d 0) = unit p := by
    funext f; simp [plus,debt]
  rw [← e]
  exact .f a .g

theorem Track.rename {d e r k t a m} (u : Track c d k t a m) (h : Emb d e r) :
    Track c e k (ren r t) (change r a) m := by
  induction u generalizing r e with
  | var j => exact .var (h.low _ j)
  | app a _ _ j l => exact .app (passiveRen a _) (j h) (l h)
  | abs a _ j => exact .abs (freeRen a _) (j h.more)
  | @eta d p x i _ j =>
    have z : ren (up r) (wk x) = wk (ren r x) := by rw [wk,renRen,renRen]; rfl
    have y := j h.more
    change Track c _ _ _ (unit (ren (up r) (wk x) ⬝ v 0)) _ at y
    rw [z] at y
    exact .eta y
  | w _ j =>
    rw [renW]
    exact .w (j h)
  | @atom p q i d a b =>
    have m := b.map (ren r) (fun z => z.rename r)
    rw [fixedRen (packetClosed a _)] at m
    change Track c _ _ (Commands.atom (ren r q)) (unit (ren r (label d (name p)))) _
    rw [h.letter]
    exact .atom a m
  | key _ _ a j l =>
    rw [← retainRen r]
    exact .key (j h) (l h) (a.rename h)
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

/-- W may expand before it is used. The fresh argument forces Apply.keep. -/
theorem Track.bind {d h x k} (u : Track c d .history h (unit x) k) :
    Track c d .term (nextW c.abc h) (unit x) k := by
  have r : Emb d (d+1) Nat.succ := ⟨fun _ j => Nat.succ_lt_succ j,fun _ => rfl⟩
  apply Track.eta
  apply Track.w
  apply Track.init
  exact .key (u.rename r) (.var (Nat.zero_lt_succ _)) (.keep fun _ _ _ =>
    ⟨0,Nat.zero_lt_succ _,rfl⟩)

theorem Track.unique {d k t a b m n} (i : Track c d k t a m) (j : Track c d k t b n) :
    a = b ∧ m = n := by
  induction i generalizing b n with
  | var => cases j; exact ⟨rfl,rfl⟩
  | app h _ _ l r =>
    cases j with
    | app _ u w => rw [units (l u).1,units (r w).1]; exact ⟨rfl,rfl⟩
    | w => exact False.elim h
  | abs e _ l =>
    cases j with
    | abs _ u => rw [units (l u).1]; exact ⟨rfl,rfl⟩
    | eta u => exact (e.2 _ (units (l u).1)).elim
  | eta _ l =>
    cases j with
    | abs e u => exact (e.2 _ (units (l u).1).symm).elim
    | eta u =>
      have h := (ap.inj (units (l u).1)).1
      rw [lowerUnique (d:=1) h]
      exact ⟨rfl,(l u).2⟩
  | w _ l =>
    cases j with
    | app h _ _ => exact False.elim h
    | w u => exact l u
  | atom _ a =>
    cases j with
    | atom _ b =>
      obtain ⟨v,z⟩ := packets (a.symm.trans b)
      rw [v,z]
      exact ⟨rfl,rfl⟩
  | key _ _ a l r =>
    cases j with
    | key u w b =>
      have e := units (l u).1
      have f := units (r w).1
      rw [(l u).2]
      subst_vars
      rw [a.unique b]
      exact ⟨rfl,rfl⟩
  | @f d x u l z a k i _ _ left right =>
    generalize e : F c.abc i x z = t at j
    cases j with
    | f p q =>
      simp only [F,ask,call,ap.injEq] at e
      obtain ⟨⟨⟨⟨_,_⟩,rfl⟩,rfl⟩,_⟩ := e
      rw [(left p).1,(right q).1,(left p).2,(right q).2]
      exact ⟨rfl,rfl⟩
    | g | pair => cases e
  | @g d i =>
    generalize e : G c.abc i = t at j
    cases j with
    | g =>
      simp only [G,ask,call,ap.injEq] at e
      rw [c.abc.inj e.1.1.1.2]
      exact ⟨rfl,rfl⟩
    | f | pair => cases e
  | pair _ _ l r =>
    cases j with
    | pair p q =>
      rw [(l p).1,(r q).1,(l p).2,(r q).2]
      exact ⟨rfl,rfl⟩

end FrontierResearch.FiniteMember
