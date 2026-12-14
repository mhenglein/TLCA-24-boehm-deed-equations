import FrontierResearch.Hierarchy.PointCube

/-! A literal vector is a binary tree of pairs with arbitrary open
entries. Branching is on the highest remaining coordinate. -/
namespace FrontierResearch.Hierarchy.Binary
open T Budget Program Trace
local infixl:72 " ⬝ " => T.ap

abbrev Data := Bits → T

def vec : Nat → Data → T
  | 0, f => f zero
  | n+1, f => tuple (vec n f) (vec n (fun g => f (add g (bit n))))

def read : Nat → Bits → T → T
  | 0, _, x => x
  | n+1, g, x => read n g (if g n then see 1 x else see 2 x)

variable {a b x y : T} {g : Bits} {n : Nat} {f h : Data}

theorem tuplePath (p : Path 0 a x) (q : Path 0 b y) :
    Path 0 (tuple a b) (tuple x y) :=
  ((applyFree ((p.lift wk (fun s => s.rename _)).arg (v 0))
    (q.lift wk (fun s => s.rename _))).app _).abs

theorem tupleCongr (p : a ≈β x) (q : b ≈β y) : tuple a b ≈β tuple x y :=
  ((((Conv.refl _).app (p.map wk fun s => s.rename _)).app
    (q.map wk fun s => s.rename _)).app (.refl _)).abs

theorem tupleInj (e : tuple a b = tuple x y) : a = x ∧ b = y := by
  have k {p q} (r : wk p = wk q) : p = q := by
    have d := congrArg (sub (one ident)) r
    rwa [dropWk,dropWk] at d
  simp only [tuple,lam.injEq,ap.injEq,true_and,and_true] at e
  exact ⟨k e.1,k e.2⟩

theorem tupleStep {t w} (p : Step w (tuple a b) t) :
    ∃ x y, Step w a x ∧ Step w b y ∧ t = tuple x y := by
  have k {r s} (e : Step w (wk r) s) : ∃ u, Step w r u ∧ s = wk u := by
    obtain ⟨u,_,rfl⟩ := unren e.par
    have d := e.inst (s:=one ident) (u:=one ident) (fun _ => stay _ _)
    change Step w (sub (one ident) (wk r)) (sub (one ident) (wk u)) at d
    rw [dropWk,dropWk] at d
    exact ⟨_,d,rfl⟩
  cases p with
  | abs p =>
    cases p with
    | app p j =>
      rw [still (p:=ident) trivial j.par]
      cases p with
      | app l r =>
        cases l with
        | app z s =>
          cases z
          obtain ⟨_,u,rfl⟩ := k s
          obtain ⟨_,v,rfl⟩ := k r
          exact ⟨_,_,u,v,rfl⟩

theorem vecPath (p : ∀ g, Below n g → Path 0 (f g) (h g)) :
    Path 0 (vec n f) (vec n h) := by
  induction n generalizing f h with
  | zero => exact p _ (zeroBelow _)
  | succ n ih =>
    exact tuplePath (ih fun g u => p g (u.raise (Nat.le_succ _)))
      (ih fun g u => p _ u.flip)

theorem vecCongr (p : ∀ g, Below n g → f g ≈β h g) : vec n f ≈β vec n h := by
  induction n generalizing f h with
  | zero => exact p _ (zeroBelow _)
  | succ n ih =>
    exact tupleCongr (ih fun g u => p g (u.raise (Nat.le_succ _)))
      (ih fun g u => p _ u.flip)

theorem vecInj (p : vec n f = vec n h) (g) (u : Below n g) : f g = h g := by
  induction n generalizing f h g with
  | zero =>
    rw [← u.clipped,clipZero]
    exact p
  | succ n ih =>
    obtain ⟨l,r⟩ := tupleInj p
    cases e : g n with
    | false => exact ih l g (u.left e)
    | true => simpa only [twice] using ih r _ (u.right e)

theorem readPath (p : Path 0 x y) (n g) : Path 0 (read n g x) (read n g y) := by
  induction n generalizing x y with
  | zero => exact p
  | succ n ih =>
    rw [read,read]
    apply ih
    split <;> exact p.app _

theorem readVec (n g f) : Path 0 (read n g (vec n f)) (f (clip n g)) := by
  induction n generalizing f with
  | zero => rw [clipZero]; exact .nil
  | succ n ih =>
    rw [read,vec,clipNext]
    split
    · exact joinFree (readPath (seePair 1 ..) _ _)
        (ih fun h => f (add h (bit n)))
    · exact joinFree (readPath (seePair 2 ..) _ _) (ih f)

end FrontierResearch.Hierarchy.Binary
