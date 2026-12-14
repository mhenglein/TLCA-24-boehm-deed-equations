import FrontierResearch.Hierarchy.Weak
import FrontierResearch.Hierarchy.Program

/-! Unbounded search on the code of an input. A stage test returns
Scott zero for success and any successor for failure. -/
namespace FrontierResearch.Hierarchy
open T HeadEval Rows Plotkin Realizers Program Budget
local infixl:72 " ⬝ " => T.ap

def reject := lam (lam second)
def check (b x k : T) := invoke (invoke b x) k ⬝ konst ⬝ reject ⬝ ident
def driver (b) :=
  lam (lam (lam (check b (v 1) (v 0) ⬝ ident ⬝ (v 2 ⬝ v 2 ⬝ v 1 ⬝ (inc ⬝ v 0)))))
def iterate (b x k) := driver b ⬝ driver b ⬝ x ⬝ k
def search (b) := lam (iterate b (v 0) (num 0))

theorem driverClosed {b} (cb : Closed b) : Closed (driver b) := by
  simp [Closed,driver,check,invoke,konst,ident,reject,second,bigger cb 3,bigger incClosed 3]

theorem searchClosed {b} (cb : Closed b) : Closed (search b) := by
  simp only [search,iterate,Closed,Scope]
  exact ⟨⟨⟨bigger (driverClosed cb) 1,bigger (driverClosed cb) 1⟩,by decide⟩,
    bigger (numClosed 0) 1⟩

theorem searchAt {b} (cb : Closed b) (x) :
    search b ⬝ x ≈β iterate b x (num 0) := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [iterate,sub,fixed (driverClosed cb),fixed (numClosed 0),one]
  exact .refl _

theorem stage {b x k} (cb : Closed b) :
    iterate b x k ≈β check b x k ⬝ ident ⬝ iterate b x (inc ⬝ k) := by
  let g := check b (v 1) (v 0) ⬝ ident ⬝ (v 2 ⬝ v 2 ⬝ v 1 ⬝ (inc ⬝ v 0))
  have e := full 3 g (push k (push x (one (driver b))))
  simp only [g,check,invoke,sub,fill,push,one,fixed cb,fixed incClosed] at e
  exact e

theorem shorter {b x k n} (cb : Closed b) (cx : Closed x) (e : Halts (iterate b x k) [] n) :
    ∃ m, m < n ∧ Halts (check b x k ⬝ ident ⬝ iterate b x (inc ⬝ k)) [] m := by
  have cd := driverClosed cb
  cases e with
  | push e => cases e with
    | push e => cases e with
      | push e => cases e with
        | pop e =>
          simp only [check,invoke,sub,ren,ext,one,fixed cb,fixed incClosed,fixedRen cd] at e
          cases e with
          | pop e =>
            simp only [sub,ext,one,fixed cb,fixed incClosed,fixed cd,fixedRen cx] at e
            cases e with
            | pop e =>
              simp only [sub,one,fixed cb,fixed incClosed,fixed cd,fixed cx] at e
              exact ⟨_,by omega,e⟩

def StageTest (b x : T) (f : Nat → Nat) :=
  ∀ i, invoke (invoke b x) (num i) ≈β num (f i)

theorem checks {b x f} (t : StageTest b x f) {i k} (e : k ≈β num i) :
    check b x k ≈β if f i = 0 then konst else second := by
  have a := (((Conv.refl (invoke b x)).app e).app (.refl ident)).trans (t i)
  apply Conv.trans (((a.app (.refl _)).app (.refl _)).app (.refl _))
  cases f i with
  | zero => exact (zeroCase konst reject).conv
  | succ j =>
    exact (succCase j konst reject).conv.trans (full 2 second (push ident (one (num j))))

theorem success {b x f} (cb : Closed b) (t : StageTest b x f)
    {i k} (e : k ≈β num i) (d : Nat) (yes : f (i+d) = 0) : iterate b x k ≈β ident := by
  induction d generalizing i k with
  | zero =>
    have c := checks t e
    rw [if_pos (show f i = 0 from yes)] at c
    exact (stage cb).trans (((c.app (.refl _)).app (.refl _)).trans (Diagonal.yes ..))
  | succ d ih =>
    have c := checks t e
    apply Conv.trans (stage cb)
    apply Conv.trans ((c.app (.refl _)).app (.refl _))
    split
    · exact Diagonal.yes ..
    · apply Conv.trans (Diagonal.no ..)
      exact ih (((Conv.refl inc).app e).trans (incNum i)) (by rwa [Nat.succ_add])

theorem failure {b x f} (cb : Closed b) (cx : Closed x) (t : StageTest b x f)
    (no : ¬ ∃ i, f i = 0) : Rigid (iterate b x (num 0)) := by
  have loop {i k n} (ck : Closed k) (e : k ≈β num i) (h : Halts (iterate b x k) [] n) :
      False := by
    induction n using Nat.strongRecOn generalizing k i with
    | ind n ih =>
      obtain ⟨m,lt,g⟩ := shorter cb cx h
      have c := checks t e
      rw [if_neg (fun j => no ⟨i,j⟩)] at c
      have y := ((c.app (.refl ident)).app (.refl (v 0))).trans (Diagonal.no ..)
      obtain ⟨_,r⟩ := reach y
      let u := iterate b x (inc ⬝ k)
      have z : Closed (check b x k) := by
        simp only [check,invoke,Closed,Scope]
        simp [cb,cx,ck,ident,reject,konst,second]
      have sp : Halts (sub (one u) (check b x k ⬝ ident ⬝ v 0)) [] m := by
        simp only [sub,fixed z,one]
        exact g
      obtain ⟨j,l,a⟩ := branch r (one u) sp
      exact ih j (by omega) (i:=i+1) (k:=inc ⬝ k) ⟨incClosed,ck⟩
        (((Conv.refl inc).app e).trans (incNum i)) a
  intro u e
  obtain ⟨_,h⟩ := reachesLam e
  exact loop (numClosed 0) (.refl _) h

theorem searchSpec {b x f} (cb : Closed b) (cx : Closed x) (t : StageTest b x f) :
    ((∃ i, f i = 0) → search b ⬝ x ≈β ident) ∧
    ((¬ ∃ i, f i = 0) → Rigid (search b ⬝ x)) := by
  constructor
  · rintro ⟨i,h⟩
    exact (searchAt cb x).trans (success cb t (.refl (num 0)) i (by simpa))
  · exact fun no _ e => failure cb cx t no _ ((searchAt cb x).symm.trans e)

end FrontierResearch.Hierarchy
