import FrontierResearch.Trace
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
