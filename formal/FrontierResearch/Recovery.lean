import FrontierResearch.Table
import FrontierResearch.Uniform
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

theorem first {x} (hx : Closed x) (n) : row n x n = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (ren Nat.succ) ih).trans (fixedRen hx _)

theorem tail {n i} (hi : i < n) (x) : row n x i = v i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (ren Nat.succ) (ih (i:=i) (by omega))

theorem rowScope {x} (hx : Closed x) (n) : Scope n (table (n+1) (row n x)) := by
  apply tableScope
  intro i hi
  by_cases e : i < n
  · rw [tail e]; exact e
  have : i = n := by omega
  subst i
  rw [first hx]
  simpa [fixedRen hx] using (scopeRen (r:=id) hx (m:=n) (by intros; omega))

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

theorem generic {n p q c s x} (hp : Scope (n+1) p) (hq : Scope (n+1) q)
    (h : Reads (n+1) c s (row n x)) :
    Solves (wrap (n+1) p) (wrap (n+1) q) x ↔
    Solves (code (n+1) c (wrap (n+1) p)) (code (n+1) c (wrap (n+1) q)) s :=
  (changeSides (residual ..) (residual ..)).trans
    ((wrap_iff ..).trans (changeSides (readBody hp h) (readBody hq h)).symm)

theorem scopeWrap (n m p) : Scope m (wrap n p) ↔ Scope (n+m) p := by
  induction n generalizing m with
  | zero => simp
  | succ n ih => simp [ih,Nat.succ_add,Nat.add_assoc]

theorem codeClosed {m c p} (hp : Scope m p) (hc : ∀ i, i < m → Closed (c i)) :
    Closed (code m c (wrap m p)) := by
  have h : Closed (wrap m p) := (scopeWrap ..).mpr hp
  apply scopeFeed (scopeRen h (m:=1) (by intros; omega))
  exact fun i hi => ⟨Nat.zero_lt_succ _,scopeRen (hc i hi) (by intros; omega)⟩

/-- The test concerns the actual code applications, before any decoding. -/
def UniformTests (f g s : T) :=
  ∃ i j, ∀ a : Env, (∀ k, Closed (a k)) →
    Join i j (ap f (sub a s)) (ap g (sub a s))

theorem closedTests {n p q c s x} (hp : Scope (n+1) p) (hq : Scope (n+1) q)
    (hc : ∀ i, i < n+1 → Closed (c i)) (h : Reads (n+1) c s (row n x)) :
    Solves (wrap (n+1) p) (wrap (n+1) q) x ↔
    UniformTests (code (n+1) c (wrap (n+1) p)) (code (n+1) c (wrap (n+1) q)) s := by
  rw [generic hp hq h, Solves,uniform]
  simp only [sub,fixed (codeClosed hp hc),fixed (codeClosed hq hc),UniformTests]

theorem selectorClosed {i m} (hi : i < m) : Closed (markers m i) :=
  (scopeWrap ..).mpr hi

/-- A concrete family requiring no separation assumption. -/
theorem recovery {n p q x} (hp : Scope (n+1) p) (hq : Scope (n+1) q) (hx : Closed x) :
    let c := markers (n+1)
    let s := table (n+1) (row n x)
    (∀ a : Env, (∀ k, Closed (a k)) → Closed (sub a s)) ∧
    (Solves (wrap (n+1) p) (wrap (n+1) q) x ↔
      UniformTests (code (n+1) c (wrap (n+1) p)) (code (n+1) c (wrap (n+1) q)) s) :=
  ⟨fun _ ha => scopeSub (rowScope hx n) (fun i _ => ha i),
    closedTests hp hq (fun _ hi => selectorClosed hi) (dispatch _ _)⟩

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
