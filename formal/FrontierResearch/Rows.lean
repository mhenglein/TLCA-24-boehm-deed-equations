import FrontierResearch.Plotkin
import FrontierResearch.Queue
/-!
Whole sets of closed solutions. The second argument either has a lambda
reduct or it can be cancelled. Only in the latter case do we need the
Plotkin witness. All source bodies remain neutral and beta normal.
-/
namespace FrontierResearch.Rows
open T Plotkin
local infixl:72 " ⬝ " => T.ap

def Rigid (b : T) := ∀ p, ¬ b ≈β lam p

theorem peel {b a t n} (r : Rigid b) (h : Run n (b ⬝ a) t) :
    ∃ u w, t = u ⬝ w ∧ b ≈β u ∧ a ≈β w := by
  induction n generalizing b a with
  | zero => cases h; exact ⟨_,_,rfl,.refl _,.refl _⟩
  | succ _ ih =>
    cases h with
    | step j l =>
      cases j with
      | beta => exact (r _ (.refl _)).elim
      | app f x =>
        obtain ⟨_,_,e,g,y⟩ := ih (fun p d => r p (f.conv.trans d)) l
        exact ⟨_,_,e,f.conv.trans g,x.conv.trans y⟩

theorem rigidApp {b} (r : Rigid b) (a) : Rigid (b ⬝ a) := by
  rintro p ⟨_,_,_,h,j⟩
  obtain ⟨_,rfl,_⟩ := peelLam j
  obtain ⟨_,_,e,_⟩ := peel r h
  contradiction

theorem rigidOfStill {b} (a : Head b) (e : ∀ {t}, Par b t → t = b) : Rigid b := by
  have same {n t} (j : Run n b t) : t = b := by
    induction n with
    | zero => cases j; rfl
    | succ _ ih =>
      cases j with
      | step u w => rw [e u] at w; exact ih w
  rintro p ⟨_,_,_,h,j⟩
  obtain ⟨_,rfl,_⟩ := peelLam j
  exact a _ (same h).symm

theorem rigidVar (i) : Rigid (v i) :=
  rigidOfStill (by simp [Head]) (by intro _ j; cases j; rfl)

theorem rigidLoop : Rigid loop :=
  rigidOfStill (by simp [Head,loop]) loopStill

theorem cancel {b d x y} (r : Rigid b) (l : Rigid d)
    (e : b ⬝ x ≈β d ⬝ y) : b ≈β d ∧ x ≈β y := by
  obtain ⟨_,_,_,h,j⟩ := e
  obtain ⟨_,_,rfl,f,a⟩ := peel r h
  obtain ⟨_,_,g,k,c⟩ := peel l j
  cases g
  exact ⟨f.trans k.symm, a.trans c.symm⟩

theorem etaLam (p) : eta (lam p) ≈β lam p := by
  apply Conv.abs
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subRen]
  have e : (fun i => one (v 0) (up Nat.succ i)) = v := by
    funext i; cases i <;> rfl
  rw [e,subId]
  exact .refl _

/-- d names the first slot, shifted beneath each new binder. -/
def freeze (d : Nat) : T → T
  | v i => v i
  | lam p => lam (freeze (d+1) p)
  | ap f x => v d ⬝ freeze d f ⬝ freeze d x

theorem frozen {d k t} (h : Scope k t) (i : d < k) :
    Scope k (freeze d t) ∧ Normal (freeze d t) := by
  induction t generalizing d k with
  | v => exact ⟨h,trivial⟩
  | lam _ ih => exact ih h (Nat.succ_lt_succ i)
  | ap _ _ f a =>
    obtain ⟨e,g⟩ := f h.1 i
    obtain ⟨j,l⟩ := a h.2 i
    simp [freeze,Head,i,e,g,j,l]

theorem identity (a) : ident ⬝ a ≈β a := (Par.beta (idle _) (idle _)).conv

theorem thaw {d} {s : Env} (h : s d ≈β ident) (t) :
    sub s (freeze d t) ≈β sub s t := by
  induction t generalizing d s with
  | v => exact .refl _
  | lam _ ih => exact (ih (d:=d+1) (s:=ext s)
      (h.map (ren Nat.succ) (fun j => j.rename _))).abs
  | ap _ _ f a => exact ((h.app (f h)).trans (identity _)).app (a h)

def useAt (n : Nat) (h x : T) := v (n+1) ⬝ freeze (n+1) h ⬝ x
def p (n h) := v n ⬝ v (n+1) ⬝ useAt n h (v n)
def q (n h) := v n ⬝ ident ⬝ useAt n h (v n)
def r (n h) := v n ⬝ ident ⬝ useAt n h (eta (v n))

theorem inputs {h} (hh : Closed h) (n) :
    Input (n+2) (p n h) ∧ Input (n+2) (q n h) ∧ Input (n+2) (r n h) := by
  obtain ⟨a,b⟩ := frozen (d:=n+1) (bigger hh (n+2)) (by omega)
  simp [Input,p,q,r,useAt,Neutral,Head,ident,eta,Trace.wk,a,b]

/-- After substituting the identity in slot one, recover H applied
to the indicated argument. -/
theorem unfreeze {n h} {s : Env} (hh : Closed h) (ha : s (n+1) ≈β ident) (y) :
    s (n+1) ⬝ sub s (freeze (n+1) h) ⬝ y ≈β h ⬝ y := by
  have j := thaw ha h
  rw [fixed hh] at j
  exact ((ha.app j).trans (identity _)).app (.refl _)

theorem forces {b a x y} (l : Rigid b) (j : b ⬝ a ⬝ x ≈β b ⬝ ident ⬝ y) :
    a ≈β ident :=
  (cancel l l (cancel (rigidApp l a) (rigidApp l ident) j).1).2

/-- Even the first argument may be open. Only slot two must be closed. -/
theorem agreeAt {n h} {s : Env} (hh : Closed h)
    (ok : ∀ b, Closed b → h ⬝ b ≈β h ⬝ eta b) (hb : Closed (s n)) :
    sub s (p n h) ≈β sub s (q n h) ↔ sub s (p n h) ≈β sub s (r n h) := by
  let b := s n
  let a := s (n+1)
  let u := a ⬝ sub s (freeze (n+1) h)
  change b ⬝ a ⬝ (u ⬝ b) ≈β b ⬝ ident ⬝ (u ⬝ b) ↔
    b ⬝ a ⬝ (u ⬝ b) ≈β b ⬝ ident ⬝ (u ⬝ eta b)
  by_cases e : ∃ t, b ≈β lam t
  · obtain ⟨t,d⟩ := e
    have j := ((etaCongr d).trans (etaLam t)).trans d.symm
    exact changeSides (.refl _) ((Conv.refl _).app ((Conv.refl _).app j.symm))
  · have l : Rigid b := fun t j => e ⟨t,j⟩
    constructor
    · intro j
      have i := forces l j
      have d := (changeSides (unfreeze hh i b) (unfreeze hh i (eta b))).mpr (ok b hb)
      exact ((Conv.refl _).app i).app d
    · intro j
      exact ((Conv.refl _).app (forces l j)).app (.refl _)

/-- The two original sets are exactly [I] and the empty set. -/
theorem originals {h} (hh : Closed h)
    (bad : ¬ (h ⬝ v 0 ≈β h ⬝ eta (v 0))) (n) {x} (hx : Closed x) :
    (Solves (wrap (n+2) (p n h)) (wrap (n+2) (q n h)) x ↔ x ≈β ident) ∧
    ¬ Solves (wrap (n+2) (p n h)) (wrap (n+2) (r n h)) x := by
  let s := row (n+1) x
  have a : s (n+1) = x := first hx _
  have b : s n = v n := tail (by omega) _
  have l : Rigid (s n) := b.symm ▸ rigidVar n
  have atX (u w) : Solves (wrap (n+2) u) (wrap (n+2) w) x ↔ sub s u ≈β sub s w :=
    (changeSides (residual ..) (residual ..)).trans (wrap_iff ..)
  constructor
  · rw [atX]
    constructor
    · intro j
      exact a ▸ forces l j
    · intro i
      have e : s (n+1) ≈β ident := a.symm ▸ i
      exact ((Conv.refl _).app e).app (.refl _)
  · intro j
    have e := (atX ..).mp j
    have i : s (n+1) ≈β ident := forces l e
    have z := (cancel (rigidApp l (s (n+1))) (rigidApp l ident) e).2
    have d := (changeSides (unfreeze hh i (s n)) (unfreeze hh i (eta (s n)))).mp z
    have t := d.inst (fun _ => v 0)
    rw [sub,sub,subEta,fixed hh,b] at t
    exact bad t

def Enc (m : Nat) (c : Env) (p q s : T) :=
  Solves (code m c (wrap m p)) (code m c (wrap m q)) s

theorem encoded {m c p q s} {a : Env} (hp : Input m p) (hq : Input m q) (j : Reads m c s a) :
    Enc m c p q s ↔ sub a p ≈β sub a q :=
  changeSides (readBody hp.1 j) (readBody hq.1 j)

/-- Tests that accept and reject independently of the markers. -/
theorem controls {h} (hh : Closed h) (n c) :
    Closed constI ∧ Enc (n+2) c (p n h) (q n h) constI ∧
    Closed (lam loop) ∧ ¬ Enc (n+2) c (p n h) (q n h) (lam loop) := by
  obtain ⟨a,b,_⟩ := inputs hh n
  have k {u} (hu : Closed u) :
      Enc (n+2) c (p n h) (q n h) (lam u) ↔
        sub (fun _ => u) (p n h) ≈β sub (fun _ => u) (q n h) := by
    apply encoded a b
    intro i _
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed hu]
    exact .refl _
  refine ⟨by simp [constI,Closed,ident],(k (u:=ident) (by simp [Closed,ident])).mpr (.refl _),
    by simp [Closed,loop,delta],?_⟩
  intro j
  exact rigidLoop _ (forces rigidLoop ((k (u:=loop) (by simp [Closed,loop,delta])).mp j))


/-- The same three bodies work simultaneously for every closed marker
sequence. In particular they work for every admissible sequence. -/
theorem counterexample (n : Nat) :
    ∃ p q r, Input (n+2) p ∧ Input (n+2) q ∧ Input (n+2) r ∧
      (∀ c : Env, (∀ i, i < n+2 → Closed (c i)) →
        ∀ s, Closed s → (Enc (n+2) c p q s ↔ Enc (n+2) c p r s)) ∧
      (∀ c, Closed constI ∧ Enc (n+2) c p q constI ∧
        Closed (lam loop) ∧ ¬ Enc (n+2) c p q (lam loop)) ∧
      (∀ x, Closed x →
        (Solves (wrap (n+2) p) (wrap (n+2) q) x ↔ x ≈β ident) ∧
        ¬ Solves (wrap (n+2) p) (wrap (n+2) r) x) := by
  obtain ⟨_,_,_,hs,hn,hb,all⟩ := Programs.enumeration
  obtain ⟨h,hh,ok,bad⟩ := witness hs hn hb all
  obtain ⟨a,b,d⟩ := inputs hh n
  refine ⟨_,_,_,a,b,d,?_,controls hh n,fun _ hx => originals hh bad n hx⟩
  intro c hc s ht
  have j : Reads (n+2) c s (fun i => s ⬝ c i) := fun _ _ => .refl _
  exact (encoded a b j).trans ((agreeAt (n:=n) (s:=fun i => s ⬝ c i) hh ok ⟨ht,hc n (by omega)⟩).trans (encoded a d j).symm)

/-- Whether the entire closed solution set determines the original set. -/
def Determines (m : Nat) (c : Env) :=
  ∀ p q u w, Input m p → Input m q → Input m u → Input m w →
    (∀ s, Closed s → (Enc m c p q s ↔ Enc m c u w s)) →
    ∀ x, Closed x → (Solves (wrap m p) (wrap m q) x ↔ Solves (wrap m u) (wrap m w) x)

theorem oneSlot (c : Env) : Determines 1 c := by
  intro p q u w _ _ _ _ e x hx
  have s : Closed (lam x) := bigger hx _
  have j : lam x ⬝ c 0 ≈β x := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed hx]
    exact .refl _
  have atX (a b) : Enc 1 c a b (lam x) ↔ Solves (wrap 1 a) (wrap 1 b) x :=
    (unary ..).trans (changeSides ((Conv.refl _).app j) ((Conv.refl _).app j))
  exact (atX p q).symm.trans ((e _ s).trans (atX u w))

theorem classification {m c} (hm : 0 < m) (hc : Markers m c) :
    Determines m c ↔ m = 1 := by
  match m with
  | 0 => omega
  | 1 => exact iff_of_true (oneSlot c) rfl
  | n+2 =>
    obtain ⟨p,q,r,a,b,d,e,_,j⟩ := counterexample n
    have i : Closed ident := by simp [Closed,ident]
    constructor
    · intro k
      have yes := (j ident i).1.mpr (.refl _)
      exact ((j ident i).2 ((k p q p r a b a d (e c hc.closed) ident i).mp yes)).elim
    · omega

end FrontierResearch.Rows
