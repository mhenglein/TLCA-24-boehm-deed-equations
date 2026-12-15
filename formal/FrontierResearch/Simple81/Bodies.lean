import FrontierResearch.Simple81.Laws

/-! Exact input bodies for issue 84. The same final prefix name is
the outer operator and the data at all four expansion sites. -/
namespace FrontierResearch.Simple81
open T Trace Plotkin Rows
local infixl:72 " ⬝ " => T.ap

/-- n counts unused middle binders in λa … b. -/
def side (n : Nat) (right : Bool) (i j : Nat) :=
  v 0 ⬝ lam (test right i j (v (n+2)) (v 1)) ⬝
    wrap 3 (swapTest right (v (n+4)))

theorem input (n right i j) : Input (n+2) (side n right i j) := by
  have e := expandVar i 1 (n+3) (by omega)
  have f := expandVar j 1 (n+3) (by omega)
  cases right <;>
    simp [side,test,swapTest,Input,Neutral,Head,e.1,e.2,f.1,f.2] <;> omega

theorem subSide {s : Env} {n} (a : Closed (s (n+1))) (right i j) :
    sub s (side n right i j) =
      s 0 ⬝ lam (test right i j (s (n+1)) (wk (s 0))) ⬝
        wrap 3 (swapTest right (s (n+1))) := by
  cases right <;> simp [side,test,swapTest,subExpand,ext,fixedRen a,wk]

theorem cancelTwo {b p q r t} (a : Rigid b) :
    b ⬝ lam p ⬝ wrap 3 r ≈β b ⬝ lam q ⬝ wrap 3 t ↔ p ≈β q ∧ r ≈β t := by
  constructor
  · intro h
    obtain ⟨j,k⟩ := cancel (rigidApp a _) (rigidApp a _) h
    exact ⟨(wrap_iff 1 p q).mp (cancel a a j).2,(wrap_iff 3 r t).mp k⟩
  · rintro ⟨j,k⟩
    exact ((Conv.refl _).app j.abs).app ((wrap_iff 3 r t).mpr k)

theorem rowLaws {s : Env} {n} (a : Closed (s (n+1))) (b : Rigid (s 0)) (i j k l) :
    sub s (side n false i j) ≈β sub s (side n true k l) ↔
      Laws (s (n+1)) (wk (s 0)) i j k l := by
  rw [subSide a,subSide a]
  exact cancelTwo b

theorem original {x} (hx : Closed x) (n i j k l) :
    Solves (wrap (n+2) (side n false i j)) (wrap (n+2) (side n true k l)) x ↔
      Laws x (v 1) i j k l := by
  have a := first hx (n+1)
  have b := tail (i:=0) (n:=n+1) (by omega) x
  have e := rowLaws (s:=row (n+1) x) (n:=n) (by rw [a]; exact hx)
    (by rw [b]; exact rigidVar _) i j k l
  rw [a,b] at e
  exact (changeSides (residual ..) (residual ..)).trans ((wrap_iff ..).trans e)

/-- The first reading is a compiled version of X. The last is Ω. -/
def readings (n : Nat) (x : T) : Env := fun i => if i = n+1 then reader x else loop

theorem closedReadings {x} (hx : Closed x) (n i) : Closed (readings n x i) := by
  unfold readings
  split
  · exact readerClosed hx
  · simp [Closed,loop,delta]

theorem rowIff {x} (hx : Closed x) (n i j k l) :
    sub (readings n x) (side n false i j) ≈β sub (readings n x) (side n true k l) ↔
    Solves (wrap (n+2) (side n false i j)) (wrap (n+2) (side n true k l)) x := by
  have e := rowLaws (n:=n) (closedReadings hx n _) (by
    simp only [readings,Ne.symm (Nat.succ_ne_zero _),if_false]
    exact rigidLoop) i j k l
  simp only [readings,Ne.symm (Nat.succ_ne_zero _),if_false,if_true] at e
  exact e.trans ((lawsIff hx ..).trans (original hx ..).symm)

end FrontierResearch.Simple81
