import FrontierResearch.Normal
namespace FrontierResearch
open T

def ident := lam (v 0)
def konst := lam (lam (v 1))
def second := lam (lam (v 0))
def middle := lam (lam (lam (v 1)))

theorem openZero : code 0 (markers 0) (v 0) = lam (v 1) ∧
    ¬ Closed (code 0 (markers 0) (v 0)) := by
  exact ⟨rfl,by change ¬ (1 < 1); omega⟩

/-- c₁,c₂ and c₁,c₂,c₃ use the same first two markers in source order. -/
def two : Env := fun i => markers 3 (i+1)
theorem twoOK : Markers 2 two :=
  ⟨fun i h => (selectors 3).closed _ (by omega),
   fun i h => (selectors 3).nf _ (by omega),
   .inl (by intros; simp [two,markers]),
   fun i j a b h => Nat.succ.inj ((selectors 3).distinct (i+1) (j+1) (by omega) (by omega) h)⟩

theorem lostArity :
    Input 2 (v 0) ∧ Input 3 (v 1) ∧
    code 2 two second ≈β code 3 (markers 3) middle ∧
    (∀ s, Solves (code 2 two second) (code 3 (markers 3) middle) s) ∧
    (∀ x, ¬ Solves second middle x) := by
  have a : Input 2 (v 0) := by simp [Input,Neutral,Head]
  have b : Input 3 (v 1) := by simp [Input,Neutral,Head]
  have e : code 2 two second ≈β code 3 (markers 3) middle :=
    (normalize a twoOK).1.trans (normalize b (selectors 3)).1.symm
  refine ⟨a,b,e,fun s => e.app (.refl s),?_⟩
  intro x j
  have l : ap second x ≈β ident := (Par.beta (idle _) (idle _)).conv
  have r : ap middle x ≈β konst := (Par.beta (idle _) (idle _)).conv
  have := uniqueNF (p:=ident) (q:=konst) (by trivial) (by trivial)
    ((changeSides l r).mp j)
  contradiction

theorem pairRead (x y) : Reads 2 (markers 2) (table 2 (push y (one x))) (push y (one x)) :=
  dispatch _ _

theorem opposite (x y) :
    Solves (code 2 (markers 2) konst) (code 2 (markers 2) second)
      (table 2 (push y (one x))) ↔ x ≈β y :=
  changeSides (readBody (p:=v 1) (by simp) (pairRead x y))
              (readBody (p:=v 0) (by simp) (pairRead x y))

theorem noProjectionSolution (x) : ¬ Solves konst second x := by
  intro h
  have all (y) : x ≈β y := (opposite x y).mp
    (necessary (p:=v 1) (q:=v 0) (n:=1) h (pairRead x y 1 (by decide)))
  have := uniqueNF (p:=ident) (q:=konst) (by trivial) (by trivial)
    ((all ident).symm.trans (all konst))
  contradiction

theorem unary (c : Env) (f g s) :
    Solves (code 1 c f) (code 1 c g) s ↔ Solves f g (ap s (c 0)) :=
  changeSides (evalCode 1 c f s) (evalCode 1 c g s)

def callI := lam (ap (v 0) ident)
def single : Env := fun _ => konst
def constI := lam ident

theorem singleOK : Markers 1 single := by
  refine ⟨fun _ _ => ?_,fun _ _ => ?_,.inl (fun _ _ => ?_),by intros; omega⟩ <;>
    simp [Closed,single,konst]

theorem reuseFails :
    Solves callI ident ident ∧ ¬ Solves (code 1 single callI) (code 1 single ident) ident ∧
    Solves (code 1 single callI) (code 1 single ident) constI ∧ ¬ Solves callI ident constI := by
  have step (x) : Solves callI ident x ↔ ap x ident ≈β x := by
    exact changeSides (Par.beta (idle _) (idle _)).conv (Par.beta (idle _) (idle _)).conv
  have orig : Solves callI ident ident :=
    (step _).mpr (Par.beta (idle _) (idle _)).conv
  have transport {s y} (e : ap s (single 0) ≈β y) :
      Solves (code 1 single callI) (code 1 single ident) s ↔ Solves callI ident y :=
    (unary ..).trans (changeSides ((Conv.refl _).app e) ((Conv.refl _).app e))
  refine ⟨orig,?_,(transport (s:=constI) (y:=ident)
    (Par.beta (idle _) (idle _)).conv).mpr orig,?_⟩
  · intro h
    have a := (step konst).mp ((transport (s:=ident) (y:=konst)
      (Par.beta (idle _) (idle _)).conv).mp h)
    have b : ap konst ident ≈β constI := (Par.beta (idle _) (idle _)).conv
    have := uniqueNF (p:=constI) (q:=konst) (by trivial) (by trivial) (b.symm.trans a)
    contradiction
  · intro h
    have b : ap constI ident ≈β ident := (Par.beta (idle _) (idle _)).conv
    have := uniqueNF (p:=ident) (q:=constI) (by trivial) (by trivial)
      (b.symm.trans ((step _).mp h))
    contradiction



def branch (c : T) := ap (ap (v 1) c) (v 0)
def test (c : T) := code 2 (markers 2) (wrap 2 (branch c))

theorem branchOK (i) (hi : i < 2) : Input 2 (branch (markers 2 i)) := by
  have g := selectorClosed hi
  have h := (selectors 2).nf i hi
  have e : Scope 2 (markers 2 i) := by
    simpa [fixedRen g] using (scopeRen (r:=id) g (m:=2) (by intros; omega))
  simp [branch,Input,Neutral,Head,h,e]

theorem testEval {s x y} (j : ap s konst ≈β x) (l : ap s second ≈β y) :
    Solves (test konst) (test second) s ↔
    ap (ap x konst) y ≈β ap (ap x second) y := by
  have r : Reads 2 (markers 2) s (push y (one x)) := by
    intro i hi
    match i with
    | 0 => exact l
    | 1 => exact j
    | _+2 => omega
  have a := readBody (branchOK 1 (by decide)).1 r
  have b := readBody (branchOK 0 (by decide)).1 r
  exact changeSides a b

/-- Transfer of any omega counterexample. Existence of the premise is external. -/
theorem omegaTransfer {p q} (hp : Closed p) (hq : Closed q)
    (same : ∀ z, Closed z → ap p z ≈β ap q z)
    (diff : ¬ ap p (v 0) ≈β ap q (v 0)) :
    ∃ x, Closed x ∧
      (∀ s, Closed s → ap s konst ≈β x → Solves (test konst) (test second) s) ∧
      ¬ Solves (wrap 2 (branch konst)) (wrap 2 (branch second)) x := by
  let x := table 2 (push q (one p))
  have e (y) : ap (ap x konst) y ≈β ap (ap x second) y ↔ ap p y ≈β ap q y :=
    changeSides ((pairRead p q 1 (by decide)).app (.refl _))
      ((pairRead p q 0 (by decide)).app (.refl _))
  refine ⟨x,tableScope ?_,?_,?_⟩
  · intro i hi
    match i with
    | 0 => exact hq
    | 1 => exact hp
    | _+2 => omega
  · intro s hs h
    exact (testEval h (.refl _)).mpr ((e _).mpr (same _ ⟨hs,selectorClosed (i:=0) (m:=2) (by decide)⟩))
  · intro h
    have a := pairRead x (v 0) 1 (by decide)
    have b := pairRead x (v 0) 0 (by decide)
    have j := necessary (n:=1) (p:=branch konst) (q:=branch second) (c:=markers 2) h a
    exact diff ((e _).mp ((testEval a b).mp j))

end FrontierResearch
