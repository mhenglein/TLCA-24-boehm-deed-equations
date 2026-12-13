import FrontierResearch.Syntax

namespace FrontierResearch.Enumerate

open FrontierResearch T

/-!
  A primitive-recursive enumeration of raw de Bruijn syntax.

  The definitions below deliberately use only `Nat.rec`, products, arrows,
  natural-number constructors, and the three constructors of `T`.  The
  auxiliary arithmetic is written out instead of using library arithmetic so
  that the resulting program has the intended simply typed lambda shape.
-/

def add : Nat → Nat → Nat
  | 0, b => b
  | Nat.succ n, b => Nat.succ (add n b)

def triangular : Nat → Nat
  | 0 => 0
  | Nat.succ n => add (triangular n) (Nat.succ n)

def diagStep (p : Nat × Nat) : Nat × Nat :=
  match p with
  | (0, j) => (Nat.succ j, 0)
  | (Nat.succ i, j) => (i, Nat.succ j)

def diag : Nat → Nat × Nat
  | 0 => (0, 0)
  | Nat.succ n => diagStep (diag n)

def pairCode : Nat → Nat → Nat
  | 0, i => triangular i
  | Nat.succ j, i => Nat.succ (pairCode j (Nat.succ i))

def split3Step (p : Nat × Nat) : Nat × Nat :=
  match p with
  | (k, 0) => (k, 1)
  | (k, 1) => (k, 2)
  | (k, Nat.succ (Nat.succ _)) => (Nat.succ k, 0)

def split3 : Nat → Nat × Nat
  | 0 => (0, 0)
  | Nat.succ n => split3Step (split3 n)

def code (tag : Nat) : Nat → Nat
  | 0 => tag
  | Nat.succ k => Nat.succ (Nat.succ (Nat.succ (code tag k)))

def decodeStep (d : Nat → T) (n : Nat) : T :=
  let sk := split3 n
  let k := sk.1
  let tag := sk.2
  match tag with
  | 0 => v k
  | 1 =>
    let p := diag k
    ap (d p.1) (d p.2)
  | Nat.succ _ =>
    lam (d k)

def fuelDecode : Nat → Nat → T
  | 0, _ => v 0
  | Nat.succ fuel, n => decodeStep (fuelDecode fuel) n

def enumerate (n : Nat) : T := fuelDecode (Nat.succ n) n

@[simp] theorem add_zero (n : Nat) : add n 0 = n := by
  induction n <;> simp [add, *]

@[simp] theorem add_succ (n b : Nat) : add n (Nat.succ b) = Nat.succ (add n b) := by
  induction n <;> simp [add, *]

theorem add_eq (n b : Nat) : add n b = n + b := by
  induction n <;> simp [add, *] <;> omega

def iterDiag : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | Nat.succ n, p => iterDiag n (diagStep p)

theorem iterDiag_commute (k : Nat) (p : Nat × Nat) :
    iterDiag k (diagStep p) = diagStep (iterDiag k p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp [iterDiag, ih]

theorem iterDiag_add (n k : Nat) : iterDiag k (diag n) = diag (add n k) := by
  induction k with
  | zero => simp [iterDiag]
  | succ k ih =>
    simp only [iterDiag, add_succ, diag]
    rw [iterDiag_commute, ih]

theorem iterDiag_succ_from (i j : Nat) :
    iterDiag (Nat.succ i) (i, j) = (Nat.succ (add i j), 0) := by
  induction i generalizing j with
  | zero => simp [iterDiag, diagStep, add]
  | succ i ih =>
    change iterDiag (Nat.succ i) (i, Nat.succ j) =
      (Nat.succ (add (Nat.succ i) j), 0)
    rw [ih]
    simp [add]

theorem diag_base (i : Nat) : diag (triangular i) = (i, 0) := by
  induction i with
  | zero => simp [triangular, diag]
  | succ i ih =>
    rw [triangular]
    rw [← iterDiag_add]
    rw [ih]
    simpa [add_zero] using iterDiag_succ_from i 0

theorem diag_pair (j i : Nat) : diag (pairCode j i) = (i, j) := by
  induction j generalizing i with
  | zero => simpa [pairCode] using diag_base i
  | succ j ih =>
    change diag (Nat.succ (pairCode j (Nat.succ i))) = (i, Nat.succ j)
    rw [diag]
    rw [ih]
    rfl

@[simp] theorem split3_code_zero (k : Nat) : split3 (code 0 k) = (k, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [code, split3, split3Step, ih]

@[simp] theorem split3_code_one (k : Nat) : split3 (code 1 k) = (k, 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [code, split3, split3Step, ih]

@[simp] theorem split3_code_two (k : Nat) : split3 (code 2 k) = (k, 2) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [code, split3, split3Step, ih]

theorem diag_le (n : Nat) : (diag n).1 ≤ n ∧ (diag n).2 ≤ n := by
  induction n with
  | zero => simp [diag]
  | succ n ih =>
    cases e : diag n with
    | mk i j =>
      have hi : i ≤ n := by simpa [e] using ih.1
      have hj : j ≤ n := by simpa [e] using ih.2
      rw [diag, e]
      cases i with
      | zero => simp [diagStep]; omega
      | succ i => simp [diagStep]; omega

/- The following code is a proof-only address for syntax trees.  It is not
   used by `enumerate`; it supplies witnesses for the coverage theorem. -/
def codeOf : T → Nat
  | v i => code 0 i
  | ap f a => code 1 (pairCode (codeOf a) (codeOf f))
  | lam b => code 2 (codeOf b)

theorem code_one_bound (k : Nat) : Nat.succ k ≤ code 1 k := by
  induction k with
  | zero => simp [code]
  | succ k ih => simp [code] at ih ⊢; omega

theorem code_two_bound (k : Nat) : Nat.succ k ≤ code 2 k := by
  induction k with
  | zero => simp [code]
  | succ k ih => simp [code] at ih ⊢; omega

theorem fuel_code : ∀ (t : T) (fuel : Nat), codeOf t < fuel →
    fuelDecode fuel (codeOf t) = t := by
  intro t
  induction t with
  | v i =>
    intro fuel h
    cases fuel with
    | zero => omega
    | succ fuel => simp [codeOf, fuelDecode, decodeStep]
  | ap f a ihf iha =>
    intro fuel h
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [fuelDecode, codeOf]
      have hh : code 1 (pairCode (codeOf a) (codeOf f)) < Nat.succ fuel := by
        simpa [codeOf] using h
      have hk : pairCode (codeOf a) (codeOf f) < fuel := by
        have hb := code_one_bound (pairCode (codeOf a) (codeOf f))
        omega
      have dp : diag (pairCode (codeOf a) (codeOf f)) =
          (codeOf f, codeOf a) := diag_pair (codeOf a) (codeOf f)
      have hf : codeOf f < fuel := by
        have hd := (diag_le (pairCode (codeOf a) (codeOf f))).1
        rw [dp] at hd
        omega
      have ha : codeOf a < fuel := by
        have hd := (diag_le (pairCode (codeOf a) (codeOf f))).2
        rw [dp] at hd
        omega
      simp [decodeStep, split3_code_one, dp, ihf fuel hf, iha fuel ha]
  | lam b ih =>
    intro fuel h
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [fuelDecode, codeOf]
      have hh : code 2 (codeOf b) < Nat.succ fuel := by
        simpa [codeOf] using h
      have hb : codeOf b < fuel := by
        have hbound := code_two_bound (codeOf b)
        omega
      simp [decodeStep, split3_code_two, ih fuel hb]

theorem covers (t : T) : ∃ n, enumerate n = t := by
  refine ⟨codeOf t, ?_⟩
  simpa [enumerate] using
    fuel_code t (Nat.succ (codeOf t)) (Nat.lt_succ_self (codeOf t))

theorem enumeration_surjective : Function.Surjective enumerate := by
  intro t
  exact covers t

end FrontierResearch.Enumerate
