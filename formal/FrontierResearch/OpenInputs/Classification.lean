import FrontierResearch.OpenInputs.Fresh
import FrontierResearch.Classification

/-! Fixed parameters, exact leading lengths (including zero), shared
source markers. Compare predicates on raw wrapper applications. -/
namespace FrontierResearch.OpenInputs
open T Rows Arities
local infixl:72 " ⬝ " => T.ap

/-- Index k is fresh for the context 0,...,k-1. -/
def Tests (k : Nat) (extra : Bool) (s : T) :=
  Closed s ∨ (extra = true ∧ ∃ u, Closed u ∧ s = u ⬝ v k)

def coded (m : Nat) (c : Env) (p : T) :=
  code m (slots (m-1) c) (wrap m p)

def Recovers (rel : Prop → Prop → Prop) (P : Nat → T → Prop)
    (k : Nat) (extra : Bool) (c : Env) (m n : Nat) :=
  ∀ p q u w, P m p → P n q → P m u → P n w →
    (∀ s, Tests k extra s → rel (Solves (coded m c p) (coded n c q) s)
      (Solves (coded m c u) (coded n c w) s)) →
    ∀ x, Closed x → rel (Solves (wrap m p) (wrap n q) x)
      (Solves (wrap m u) (wrap n w) x)

def Implies (a b : Prop) := a → b

def Good (extra : Bool) (m n : Nat) :=
  (m = n ∧ (m ≤ 1 ∨ extra = true)) ∨ (m = 0 ∧ 2 ≤ n) ∨ (n = 0 ∧ 2 ≤ m)

variable {P : Nat → T → Prop} {k m n : Nat} {extra : Bool} {c : Env}

theorem twice (h : Recovers Implies P k extra c m n) :
    Recovers Iff P k extra c m n := by
  intro p q u w a b d e j x hx
  exact ⟨h p q u w a b d e (fun s hs => (j s hs).mp) x hx,
    h u w p q d e a b (fun s hs => (j s hs).mpr) x hx⟩

theorem solvedFlip (p q x) : Solves p q x ↔ Solves q p x :=
  ⟨Conv.symm,Conv.symm⟩

theorem swap (h : Recovers Iff P k extra c m n) :
    Recovers Iff P k extra c n m := by
  intro p q u w a b d e j x hx
  exact (solvedFlip ..).trans ((h q p w u b a e d
    (fun s hs => (solvedFlip ..).trans ((j s hs).trans (solvedFlip ..))) x hx).trans
      (solvedFlip ..))

theorem neutralRigid {p} (h : Neutral p) : Rigid p :=
  rigidOfStill h.1 (still h.2)

theorem zeroZero {p q} (hp : Neutral p) (hq : Neutral q) (c s x) :
    Solves (coded 0 c p) (coded 0 c q) s ↔ Solves p q x := by
  refine (changeSides (evalCode 0 ..) (evalCode 0 ..)).trans ?_
  exact ⟨fun h => Conv.app h (.refl _),fun h =>
    (cancel (neutralRigid hp) (neutralRigid hq) h).1⟩

theorem gap {p} (hp : Neutral p) (n q x) :
    ¬ Solves p (wrap (n+2) q) x := fun e =>
  rigidApp (neutralRigid hp) x _ (Conv.trans e (residual (n+1) q x))

/-- The data from any positive diagonal with an extra observation
can be tested at an arbitrary closed X. The first reading is X. -/
theorem diagonalTest {d} (hc : Markers (d+1) (slots d c))
    {x} (hx : Closed x) (k : Nat) :
    ∃ s, Tests k true s ∧ s ⬝ c 0 ≈β x ∧
      ∀ p q, Input (d+1+k) p → Input (d+1+k) q →
        (Solves (wrap (d+1) p) (wrap (d+1) q) x ↔
          Solves (coded (d+1) c p) (coded (d+1) c q) s) := by
  obtain ⟨u,hu,f⟩ := oneFresh hc hx
  have h := (f k).1
  rw [slots,Nat.sub_self] at h
  exact ⟨_,.inr ⟨rfl,u,hu,rfl⟩,h,fun p q hp hq =>
    (f k).2 p q ((scopeWrap ..).mpr hp.1) ((scopeWrap ..).mpr hq.1)⟩

theorem unaryTest {x} (hx : Closed x) (c p q) :
    Solves (coded 1 c p) (coded 1 c q) (lam x) ↔ Solves (wrap 1 p) (wrap 1 q) x := by
  have j : lam x ⬝ slots 0 c 0 ≈β x := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed hx]
    exact .refl _
  exact (unary ..).trans (changeSides ((Conv.refl _).app j) ((Conv.refl _).app j))

theorem positive (hi : ∀ i t, P i t → Input (i+k) t)
    (hc : Markers m (slots (m-1) c)) (ok : Good extra m n) :
    Recovers Implies P k extra c m n := by
  intro p q u w a b d e j x hx h
  rcases ok with ⟨rfl,small⟩ | ⟨rfl,hn⟩ | ⟨rfl,hm⟩
  · cases m with
    | zero =>
      have z {t v} (ht : P 0 t) (hv : P 0 v) :=
        zeroZero (hi _ _ ht).2 (hi _ _ hv).2 c x x
      exact (z d e).mp (j _ (.inl hx) ((z a b).mpr h))
    | succ m =>
      rcases small with one | rfl
      · have eq : m = 0 := by omega
        subst m
        exact (unaryTest hx c u w).mp
          (j _ (.inl (Plotkin.bigger hx _)) ((unaryTest hx c p q).mpr h))
      · obtain ⟨s,hs,_,t⟩ := diagonalTest (d:=m) hc hx k
        exact (t u w (hi _ _ d) (hi _ _ e)).mpr
          (j s hs ((t p q (hi _ _ a) (hi _ _ b)).mp h))
  · obtain ⟨r,rfl⟩ : ∃ r, n = r+2 := ⟨n-2,by omega⟩
    exact (gap (hi _ _ a).2 r q x h).elim
  · obtain ⟨r,rfl⟩ : ∃ r, m = r+2 := ⟨m-2,by omega⟩
    exact (gap (hi _ _ b).2 r p x (Conv.symm h)).elim

/-- The zero-unary examples are independent of the probe and the markers. -/
theorem zeroOne {t} (ht : Closed t) (nt : Normal t) (c s x) :
    ¬ Solves (coded 0 c (v 0)) (coded 1 c (v 1 ⬝ t)) s ∧
    (Solves (v 0) (wrap 1 (v 1 ⬝ t)) x ↔ x ≈β t) := by
  have hit (y) : wrap 1 (v 1 ⬝ t) ⬝ y ≈β v 0 ⬝ t := by
    change lam (v 1 ⬝ t) ⬝ y ≈β _
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [sub,fixed ht]
    exact .refl _
  constructor
  · intro h
    have z : v 0 ≈β v 0 ⬝ t :=
      (changeSides (evalCode 0 ..) ((evalCode 1 ..).trans (hit _))).mp h
    have e := uniqueNF (p:=v 0) (q:=v 0 ⬝ t) trivial ⟨by simp [Head],trivial,nt⟩ z
    contradiction
  · refine (changeSides (.refl _) (hit x)).trans ?_
    exact ⟨fun j => (cancel (rigidVar 0) (rigidVar 0) j).2,fun j => (Conv.refl _).app j⟩

theorem impossible01 (lo : ∀ i t, Clean 1 i t → P i t) :
    ¬ Recovers Iff P k extra c 0 1 := by
  intro recov
  have ci : Closed ident := by simp [Closed,ident]
  have ck : Closed konst := by simp [Closed,konst]
  have a := lo 0 (v 0) (by simp [Clean,Input,Neutral,Head])
  have b := lo 1 (v 1 ⬝ ident) (by simp [Clean,Input,Neutral,Head,ident])
  have d := lo 1 (v 1 ⬝ konst) (by simp [Clean,Input,Neutral,Head,konst])
  have j := recov _ _ _ _ a b a d (fun s _ =>
    iff_of_false (zeroOne ci trivial c s ident).1 (zeroOne ck trivial c s ident).1) ident ci
  have z := (zeroOne ck trivial c ident ident).2.mp
    (j.mp ((zeroOne ci trivial c ident ident).2.mpr (.refl _)))
  have := uniqueNF (p:=ident) (q:=konst) trivial trivial z
  contradiction

theorem equalPositive (lo : ∀ i t, Clean 1 i t → P i t)
    (h : Recovers Iff P k extra c (m+1) (n+1)) : m = n := by
  have a (i) := lo (i+1) (firstBody i)
    ⟨⟨Diagram.widen (firstInput i).1 (by omega),(firstInput i).2⟩,firstEtaFree i⟩
  have b (i) := lo (i+1) (duplicateBody i)
    ⟨⟨Diagram.widen (duplicateInput i).1 (by omega),(duplicateInput i).2⟩,duplicateEtaFree i⟩
  have both (i j s) : Solves (coded (i+1) c (firstBody i)) (coded (j+1) c (firstBody j)) s ∧
      Solves (coded (i+1) c (duplicateBody i)) (coded (j+1) c (duplicateBody j)) s := by
    have eval (l) (p : T) (hp : Input (l+1) p) :
        coded (l+1) c p ⬝ s ≈β sub (fun t => s ⬝ slots l c t) p :=
      readBody hp.1 (fun _ _ => .refl _)
    constructor
    · apply (changeSides (eval i _ (firstInput i)) (eval j _ (firstInput j))).mpr
      simp only [firstBody,sub,slots,Nat.sub_self]
      exact .refl _
    · apply (changeSides (eval i _ (duplicateInput i)) (eval j _ (duplicateInput j))).mpr
      simp only [duplicateBody,sub,slots,Nat.sub_self]
      exact .refl _
  have z := (h _ _ _ _ (a m) (a n) (b m) (b n) (fun s _ =>
    iff_of_true (both m n s).1 (both m n s).2) selfLambda selfLambdaClosed).mpr
      (duplicateOriginalSolves m n)
  rcases Nat.lt_trichotomy m n with l | e | g
  · exact (firstOriginalFails l z).elim
  · exact e
  · exact (firstOriginalFails g (Conv.symm z)).elim

theorem longClosed (lo : ∀ i t, Clean 1 i t → P i t)
    (hc : Markers (m+2) (slots (m+1) c)) :
    ¬ Recovers Iff P k false c (m+2) (m+2) := by
  intro h
  obtain ⟨p,q,r,a,b,d,agreeAt,orig⟩ := guardedLoss m 0
  have ci : Closed ident := by simp [Closed,ident]
  have j := h p q p r (lo _ _ a) (lo _ _ b) (lo _ _ a) (lo _ _ d) (by
    intro s hs
    have cs : Closed s := hs.elim id (fun e => by cases e.1)
    have e := agreeAt (slots (m+1) c) s ⟨cs,hc.closed m (by omega)⟩
    exact e.1.trans e.2.symm) ident ci
  exact (orig ident ci).2 (j.mp ((orig ident ci).1.mpr (.refl _)))

theorem necessaryLengths (lo : ∀ i t, Clean 1 i t → P i t)
    (hc : Markers m (slots (m-1) c)) (h : Recovers Iff P k extra c m n) :
    Good extra m n := by
  match m,n with
  | 0,0 => exact .inl ⟨rfl,.inl (by decide)⟩
  | 0,1 => exact (impossible01 lo h).elim
  | 1,0 => exact (impossible01 lo (swap h)).elim
  | 0,_+2 => exact .inr (.inl ⟨rfl,by omega⟩)
  | _+2,0 => exact .inr (.inr ⟨rfl,by omega⟩)
  | i+1,j+1 =>
    have eq := equalPositive lo h
    subst j
    refine .inl ⟨rfl,?_⟩
    cases i with
    | zero => exact .inl (by decide)
    | succ d =>
      cases extra with
      | true => exact .inr rfl
      | false => exact (longClosed (m:=d) lo hc h).elim

/-- Applies to any class containing the one-parameter whole-input
examples and contained in the k-parameter normal inputs. -/
theorem classification (lo : ∀ i t, Clean 1 i t → P i t)
    (hi : ∀ i t, P i t → Input (i+k) t) (hc : Markers m (slots (m-1) c)) :
    (Recovers Implies P k extra c m n ↔ Good extra m n) ∧
    (Recovers Iff P k extra c m n ↔ Good extra m n) :=
  ⟨⟨fun h => necessaryLengths lo hc (twice h),positive hi hc⟩,
    ⟨necessaryLengths lo hc,fun h => twice (positive hi hc h)⟩⟩

end FrontierResearch.OpenInputs
