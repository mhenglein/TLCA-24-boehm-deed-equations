import FrontierResearch.Simple81.Growth

/-! The remaining four vectors cannot be separated without persistent
growth. This is a necessary condition, not a test for equality. -/
namespace FrontierResearch.Simple81
open T Rows Trace
local infixl:72 " ⬝ " => T.ap

/-- Pass from a raw deed test to its normalized equation at the same probe. -/
theorem Vector.normalizedIff {n c} (hc : Markers (n+2) c) (v : Vector) (s : T) :
    v.accepts n c s ↔
      Solves (normalized c (side n false v.i v.j)) (normalized c (side n true v.k v.l)) s :=
  changeSides ((normalize (input ..) hc).1.app (.refl s))
    ((normalize (input ..) hc).1.app (.refl s))

namespace Length
def growth (p : T) :=
  ∀ N : Nat, Persists (fun t => ∀ d, d ≤ N → allThree d t) p

/-- A bound need only hold on a cofinal set of reducts, for one name. -/
theorem unbounded {p i} (g : growth p) (hi : i ≤ 2) (N : Nat) :
    ∃ n t, Run n p t ∧ ∀ {m u}, Run m t u → ∃ d, N < d ∧ atLength i d u := by
  obtain ⟨n,t,j,h⟩ := g (N+1)
  refine ⟨n,t,j,?_⟩
  intro m u e
  obtain ⟨x,y,z⟩ := h e (N+1) (by omega)
  refine ⟨N+1,by omega,?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> assumption

theorem lengthBound {p i d k} (h : has p i d k) : d ≤ ht p + k := by
  induction p generalizing k i with
  | v j => simp only [has,ht] at *; omega
  | lam t ih =>
    have := ih (i:=i+1) (k:=0) h
    rw [ht]; omega
  | ap f t l r =>
    rw [ht]
    rcases h with a|b
    · have := l a; omega
    · have := r b; omega

theorem noNF {p u} (g : growth p) (e : p ≈β u) (h : Normal u) : False := by
  have stable {t w n} (j : Run n t w) (a : Normal t) : w = t := by
    induction j with
    | nil => rfl
    | step s _ ih => cases still a s; exact ih a
  obtain ⟨_,t,r,l⟩ := (g (ht u+1)).ofConv e
  have same := stable r h
  subst t
  have y := (l .nil (ht u+1) (by omega)).2.1
  have b := lengthBound y
  omega

theorem rowGrowth {s : Env} {n i k j l}
    (ca : Closed (s (n+1))) (cb : Closed (s 0))
    (ei : i ≤ 1) (ek : k ≤ 1) (ej : j ≤ 1) (el : l ≤ 1)
    (yes : atRow s n i 0 k 1) (no : ¬atRow s n j 0 l 1) :
    Rigid (s 0) ∧ growth (swapTest false (s (n+1))) := by
  have r : Rigid (s 0) := by
    intro p h
    apply no
    exact (oneAgree ca cb h (by unfold Mask.digit; omega)).mp yes
  have f (i k) : atRow s n i 0 k 1 ↔ Laws (s (n+1)) (s 0) i 0 k 1 := by
    have e := rowLaws ca r i 0 k 1
    rw [wk,fixedRen cb] at e
    exact e
  exact ⟨r,simultaneous _ (stepLengths ca cb r ei ek ej el ((f ..).mp yes)
    (fun h => no ((f ..).mpr h)))⟩

/-- Any separating closed probe between two survivors must have a
rigid last reading. Its first reading applied to fresh names must grow. -/
theorem separation {n c} (hc : Markers (n+2) c) {v w : Vector}
    (hv : v.survives) (hw : w.survives) {x} (hx : Closed x)
    (yes : v.accepts n c x) (no : ¬w.accepts n c x) :
    Rigid (x ⬝ c 0) ∧ growth (swapTest false (x ⬝ c (n+1))) := by
  let s := fun i => x ⬝ c i
  have closed (i) (h : i < n+2) : Closed (s i) := ⟨hx,hc.closed i h⟩
  have test (v : Vector) : v.accepts n c x ↔ atRow s n v.i v.j v.k v.l :=
    encoded (input ..) (input ..) (fun _ _ => .refl _)
  replace yes := (test v).mp yes
  replace no := mt (test w).mpr no
  obtain ⟨j,l,ei,ek⟩ := (Vector.survivor _).mp hv
  obtain ⟨j',l',ei',ek'⟩ := (Vector.survivor _).mp hw
  rw [j,l] at yes
  rw [j',l'] at no
  exact rowGrowth (closed _ (by omega)) (closed _ (by omega)) ei ek ei' ek' yes no

end Length
end FrontierResearch.Simple81
