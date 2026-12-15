import FrontierResearch.Simple81.Persist

/-! From a difference between the direct sites to persistence at
every length. Use x = v 2, y = v 0 and z = v 1 in A x y z. -/
namespace FrontierResearch.Simple81.Length
open T Trace Plotkin Rows
local infixl:72 " ⬝ " => T.ap

variable {a b x p : T} {i j k l d n : Nat}

theorem scopedCopy (c : Scope n p) (x z t) : Copy x z t n p p := by
  induction p generalizing n with
  | v => exact .bound c
  | lam _ ih => exact .abs (ih c)
  | ap _ _ l r => exact .app (l c.1) (r c.2)

theorem leftCopy (ca : Closed a) (cb : Closed b) (r : Rigid b) (e : i ≤ 1) :
    Copy 2 1 b 0 (swapTest false a) (test false i 0 a b) :=
  .app (.app (.app (scopedCopy ca ..) (.bare (by decide)))
    (.ground (i:=0) (by decide) (by decide) (Ground.direct cb r e)))
    (.packet (by decide) cb (.refl _))

theorem rightCopy (ca : Closed a) (cb : Closed b) (r : Rigid b) (e : k ≤ 1) :
    Copy 0 1 (eta b) 0 (swapTest false a) (test true k 1 a b) :=
  .app (.app (.app (scopedCopy ca ..)
    (.ground (i:=2) (by decide) (by decide) (Ground.direct cb r e))) (.bare (by decide)))
    (.packet (by decide) (Ground.direct cb r (i:=1) (by decide)).closed (.refl _))

theorem unchanged {σ τ} (h : ¬Persists (atLength i 0) p)
    (same : ∀ j, j ≠ i → σ j = τ j)
    (applied : ∀ ρ x, ren ρ (σ i) ⬝ x ≈β ren ρ (τ i) ⬝ x) : sub σ p ≈β sub τ p := by
  apply Classical.byContradiction
  intro ne
  apply h
  refine ⟨0,p,.nil,?_⟩
  intro m u j
  apply Classical.byContradiction
  intro bad
  have e := (adjust same applied bad).1 rfl
  exact ne ((j.inst _).conv.trans (e.trans (j.inst _).conv.symm))

theorem applied {b} (cb : Closed b) (e : i ≤ 1) (ρ x) :
    ren ρ (expand i b) ⬝ x ≈β b ⬝ x := by
  rw [renExpand,fixedRen cb]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact .refl _
  · exact etaCall ..

theorem sameLeft (ca : Closed a) (cb : Closed b) (e : i ≤ 1) (f : j ≤ 1)
    (h : ¬Persists (atLength 0 0) (swapTest false a)) :
    test false i 0 a b ≈β test false j 0 a b := by
  let σ (k) := push (expand k b) (push (v 0 ⬝ b) (one (v 0)))
  have u (k) : sub (σ k) (swapTest false a) = test false k 0 a b := by
    change sub (σ k) (a ⬝ v 2 ⬝ v 0 ⬝ v 1) = _
    simp only [sub,fixed ca]; rfl
  rw [← u,← u]
  apply unchanged h
  · intro l w; cases l with
    | zero => contradiction
    | succ => rfl
  · exact fun ρ x => (applied cb e ρ x).trans (applied cb f ρ x).symm

theorem sameRight (ca : Closed a) (cb : Closed b) (e : i ≤ 1) (f : j ≤ 1)
    (h : ¬Persists (atLength 2 0) (swapTest false a)) :
    test true i 1 a b ≈β test true j 1 a b := by
  let σ (k) := push (v 0) (push (v 0 ⬝ eta b) (one (expand k b)))
  have u (k) : sub (σ k) (swapTest false a) = test true k 1 a b := by
    change sub (σ k) (a ⬝ v 2 ⬝ v 0 ⬝ v 1) = _
    simp only [sub,fixed ca]; rfl
  rw [← u,← u]
  apply unchanged h
  · intro l w; match l with
    | 0 | 1 => rfl
    | 2 => contradiction
    | _+3 => rfl
  · exact fun ρ x => (applied cb e ρ x).trans (applied cb f ρ x).symm

theorem swap (ca : Closed a) (e : swapTest false a ≈β swapTest true a)
    (h : Persists (atLength 2 d) (swapTest false a)) :
    Persists (atLength 1 d) (swapTest false a) := by
  let ρ : Nat → Nat := fun i => if i = 2 then 1 else if i = 1 then 2 else i
  have j := h.rename ρ
  have w : ren ρ (swapTest false a) = swapTest true a := by
    change ren ρ (a ⬝ v 2 ⬝ v 0 ⬝ v 1) = _
    simp only [ren,fixedRen ca]; rfl
  rw [w] at j
  exact j.ofConv e.symm

def allThree (d : Nat) (t : T) :=
  atLength 2 d t ∧ atLength 0 d t ∧ atLength 1 d t

theorem stepLengths (ca : Closed a) (cb : Closed b) (r : Rigid b)
    (ei : i ≤ 1) (ek : k ≤ 1) (ej : j ≤ 1) (el : l ≤ 1)
    (yes : Laws a b i 0 k 1) (no : ¬Laws a b j 0 l 1) (d) :
    Persists (allThree d) (swapTest false a) := by
  have left := leftCopy ca cb r ei
  have right := rightCopy ca cb r ek
  induction d with
  | zero =>
    have x : Persists (atLength 2 0) (swapTest false a) := by
      apply Classical.byContradiction
      intro h
      have y : ¬Persists (atLength 0 0) (swapTest false a) :=
        fun j => h (bareAcross right left yes.1.symm j)
      exact no ⟨(changeSides (sameLeft ca cb ei ej y) (sameRight ca cb ek el h)).mp yes.1,yes.2⟩
    exact x.both ((bareAcross left right yes.1 x).both (swap ca yes.2 x))
  | succ d ih =>
    have z : Persists (atLength 1 d) (swapTest false a) := ih.map (fun _ h => h.2.2)
    have x := longer right left yes.1.symm (r _) z
    have y := longer left right yes.1 (fun h => r _ h.symm) z
    exact x.both (y.both (swap ca yes.2 x))

theorem simultaneous (p) (h : ∀ d, Persists (allThree d) p) (N : Nat) :
    Persists (fun t => ∀ d, d ≤ N → allThree d t) p := by
  induction N with
  | zero =>
    apply (h 0).map
    intro _ e d k; obtain rfl : d = 0 := by omega
    exact e
  | succ k ih =>
    apply (ih.both (h (k+1))).map
    intro _ j d e
    rcases Nat.eq_or_lt_of_le e with rfl|l
    · exact j.2
    · exact j.1 d (by omega)

end FrontierResearch.Simple81.Length
