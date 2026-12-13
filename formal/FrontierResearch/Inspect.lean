import FrontierResearch.Observer

namespace FrontierResearch.Observe
open T Plotkin Trace Rows
local infixl:72 " ⬝ " => T.ap

/-- A relation attaches syntax to possible presentations. One closed
program must work for all presentations of all the indicated terms. -/
def Sorts (R : T → T → Prop) :=
  ∀ f : T → T, (∀ t, Closed (f t)) →
    ∃ c, Closed c ∧ ∀ t x, R t x → c ⬝ x ≈β f t

def splitWith (c l r : T) := lam (wk c ⬝ (v 0 ⬝ wk l) ⬝ (v 0 ⬝ wk r))

theorem splitClosed {c l r} (a : Closed c) (b : Closed l) (d : Closed r) :
    Closed (splitWith c l r) :=
  ⟨⟨rise a,Nat.zero_lt_succ _,rise b⟩,Nat.zero_lt_succ _,rise d⟩

theorem splits (c l r x) : splitWith c l r ⬝ x ≈β c ⬝ (x ⬝ l) ⬝ (x ⬝ r) := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,dropWk,one]
  exact .refl _

theorem combine {P Q R : T → T → Prop} (a : Sorts P) (b : Sorts Q)
    {l r} (cl : Closed l) (cr : Closed r) (back : T → T → T)
    (link : ∀ t x, R t x → ∃ u w y z, P u y ∧ Q w z ∧
      x ⬝ l ≈β y ∧ x ⬝ r ≈β z ∧ back u w = t) : Sorts R := by
  intro f hf
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice fun u =>
    b (fun w => f (back u w)) (fun _ => hf _)
  obtain ⟨g,hg,d⟩ := a c (fun i => (hc i).1)
  refine ⟨_,splitClosed hg cl cr,?_⟩
  intro t x h
  obtain ⟨u,w,y,z,p,q,j,k,i⟩ := link t x h
  apply Conv.trans (splits ..)
  apply Conv.trans ((((Conv.refl _).app j).trans (d u y p)).app k)
  rw [← i]
  exact (hc u).2 w z q

/-- Give two indices to test under binders, even for zero active names. -/
def passive (n k i : Nat) := pile (k+1) (markers (n+2) i)

theorem passiveClosed {n i} (h : i < n+2) (k) : Closed (passive n k i) :=
  pileScope (selectorClosed h) _

def unbind (j : Nat) : Nat → Nat
  | 0 => j
  | i+1 => i

def probe (j : Nat) : T → T
  | lam b => ren (unbind j) b
  | t => t ⬝ v j

inductive Seen (n k : Nat) : T → T → Prop where
  | atom (i x) (bound : i < n+2)
      (read : ∀ j, n ≤ j → j < n+2 →
        x ⬝ passive n k j ≈β passive n k i ⬝ passive n k j) : Seen n k (v i) x
  | app {p q x y z} (op : Seen n k p x) (arg : Seen n k q y)
      (e : z ≈β x ⬝ y) (step : ∀ i, p = v i → x ⬝ y ≈β passive n k i ⬝ y) :
      Seen n k (p ⬝ q) z
  | abs {p x} (read : ∀ j, n ≤ j → j < n+2 →
      Seen n k (ren (unbind j) p) (x ⬝ passive n k j)) : Seen n k (lam p) x

theorem Seen.change {n k t x y} (h : Seen n k t x) (e : y ≈β x) : Seen n k t y := by
  induction h generalizing y with
  | atom i x u r => exact .atom _ _ u (fun j a b => (e.app (.refl _)).trans (r j a b))
  | app op arg d s => exact .app op arg (e.trans d) s
  | abs _ ih => exact .abs fun j a b => ih j a b (e.app (.refl _))

theorem Seen.applyProbe {n k p x} (h : Seen n k p x) {j} (a : n ≤ j) (b : j < n+2) :
    Seen n k (probe j p) (x ⬝ passive n k j) := by
  have d : Seen n k (v j) (passive n k j) := .atom _ _ b (fun _ _ _ => .refl _)
  cases h with
  | atom i x u r =>
    exact .app (.atom _ _ u r) d (.refl _) (by intro i e; cases e; exact r _ a b)
  | app op arg e s => exact .app (.app op arg e s) d (.refl _) (by intros; contradiction)
  | abs r => exact r _ a b

/-- Stack at a neutral term. Its children are arbitrary presentations
that will be sorted at the next smaller height. -/
inductive Stack (n : Nat) (R : T → T → Prop) : Nat → T → T → Prop where
  | start {i} (hi : i < n+2) : Stack n R 0 (v i) (markers (n+2) i)
  | next {j f s q y} (a : Stack n R j f s) (b : R q y) :
      Stack n R (j+1) (f ⬝ q) (pair s y)

theorem stackSort {n R} (h : Sorts R) (p) : Sorts (Stack n R p) := by
  induction p with
  | zero =>
    intro f hf
    refine ⟨_,tableScope (a:=fun i => f (v i)) (m:=n+2) (fun _ _ => hf _),?_⟩
    intro t x e
    cases e with
    | start hi => exact dispatch _ _ _ hi
  | succ _ ih =>
    apply combine ih h (l:=konst) (r:=second) (by simp [konst]) (by simp [second]) ap
    intro t x e
    cases e with
    | next a b => exact ⟨_,_,_,_,a,b,firstOf ..,secondOf ..,rfl⟩


def rank : T → Nat
  | v _ => 0
  | ap f a => max (rank f) (rank a + 1)
  | lam p => rank p + 1

def depth : T → Nat
  | v _ => 0
  | ap f a => max (depth f) (depth a) + 1
  | lam p => depth p + 1

def Family (n k h b : Nat) (t x : T) :=
  Normal t ∧ EtaFree t ∧ rank t ≤ h ∧ depth t ≤ b ∧ Seen n k t x

theorem unpackStack {n k h b t x} (f : Family n k (h+1) b t x) (a : Head t) (bk : b ≤ k) :
    ∃ p s, p ≤ depth t ∧ Stack n (Family n k h b) p t s ∧
      (∀ y, (∀ i, t = v i → x ⬝ y ≈β passive n k i ⬝ y) →
        x ⬝ y ≈β pile (k-p) (pair s y)) := by
  induction t generalizing x with
  | lam => exact (a _ rfl).elim
  | v i =>
    cases f.2.2.2.2 with
    | atom _ _ u _ => exact ⟨0,_,Nat.le_refl _,.start u,fun y e =>
        (e i rfl).trans (pushPile ..)⟩
  | ap t q ih _ =>
    rcases f with ⟨nt,et,h1,h2,r⟩
    simp only [rank,depth] at h1 h2
    cases r with
    | @app _ _ op arg _ ot atq e s =>
      obtain ⟨p,l,d,g,read⟩ := ih ⟨nt.2.1,et.1,by omega,by omega,ot⟩ nt.1
      have aq : Family n k h b q arg := ⟨nt.2.2,et.2,by omega,by omega,atq⟩
      refine ⟨p+1,_,by simp only [depth]; omega,.next g aq,fun y _ => ?_⟩
      have u := e.trans (read arg s)
      rw [show k-p = k-(p+1)+1 by omega] at u
      exact (u.app (.refl _)).trans (pushPile ..)

theorem readAtom {n k t x} (e : Seen n k t x) (i) (h : t = v i) :
    x ⬝ passive n k n ≈β passive n k i ⬝ passive n k n := by
  subst t
  cases e with
  | atom _ _ _ test => exact test n (by omega) (by omega)

def peelStack (g : T) := lam (wk g ⬝ (v 0 ⬝ konst))

theorem peeled (g s z) : peelStack g ⬝ pair s z ≈β g ⬝ s := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,dropWk,one,konst,ext]
  exact (Conv.refl _).app (firstOf ..)

def Bunched (n k : Nat) (R : T → T → Prop) (t x : T) :=
  ∃ p s, p ≤ k ∧ Stack n R p t s ∧
    x ⬝ passive n k n ≈β pile (k-p) (pair s (passive n k n))

theorem sortBunch {n k R} (a : Sorts R) : Sorts (Bunched n k R) := by
  intro out ho
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun p => stackSort (n:=n) a p out ho
  let c := pad k (fun p => peelStack (g p))
  have hc : ∀ i, Closed (c i) :=
    padClosed (fun p => show Closed (peelStack (g p)) from
      ⟨rise (hg p).1,Nat.zero_lt_succ _,by simp [konst]⟩)
  let d := passive n k n
  have hd : Closed d := passiveClosed (by omega) _
  refine ⟨lam (feed (k+1) (v 0 ⬝ d) c),
    scopeFeed (m:=k+1) ⟨Nat.zero_lt_succ _,bigger hd 1⟩ (fun i _ => bigger (hc i) 1),?_⟩
  rintro t x ⟨p,s,hp,h,l⟩
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subFeed,sub,sub,one,fixed hd]
  apply Conv.trans (feedEq (b:=c) l (fun i _ => by rw [fixed (hc i)]; exact .refl _))
  apply Conv.trans (inspect hp _ _)
  exact (peeled ..).trans ((hg p).2 _ _ h)

theorem neutralSort {n k h b} (bk : b ≤ k) (a : Sorts (Family n k h b)) :
    Sorts (fun t x => Family n k (h+1) b t x ∧ Head t) := by
  intro f hf
  obtain ⟨c,hc,u⟩ := sortBunch (n:=n) (k:=k) a f hf
  refine ⟨c,hc,?_⟩
  rintro t x ⟨g,nt⟩
  obtain ⟨p,s,e,h,r⟩ := unpackStack g nt bk
  exact u t x ⟨p,s,Nat.le_trans e (Nat.le_trans g.2.2.2.1 bk),h,r _ (readAtom g.2.2.2.2)⟩

theorem zeroSort (n k b) : Sorts (Family n k 0 b) := by
  have empty : Sorts (fun _ _ => False) :=
    fun _ _ => ⟨ident,by simp [Closed,ident],by simp⟩
  intro f hf
  obtain ⟨c,hc,u⟩ := sortBunch (n:=n) (k:=k) empty f hf
  refine ⟨c,hc,?_⟩
  rintro t x ⟨_,_,h,_,e⟩
  cases t with
  | ap | lam => simp [rank] at h
  | v i =>
    cases e with
    | atom _ _ hi test =>
      exact u _ _ ⟨0,_,Nat.zero_le _,.start hi,
        (test n (by omega) (by omega)).trans (pushPile ..)⟩

end FrontierResearch.Observe
