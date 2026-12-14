import FrontierResearch.Church

/-! Finite simultaneous return tests. The factor of M + 1 need only
have no proper divisor ≥ 2. The terms can be open and divergent. -/
namespace FrontierResearch.Period
open T Church
local infixl:72 " ⬝ " => T.ap

def Prime (k : Nat) := 2 ≤ k ∧ ∀ d, 2 ≤ d → d ∣ k → d = k

theorem primeFactor (m : Nat) (hm : 2 ≤ m) : ∃ k, Prime k ∧ k ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases ok : Prime m
    · exact ⟨m,ok,Nat.dvd_refl _⟩
    apply Classical.byContradiction
    intro no
    apply ok
    refine ⟨hm,?_⟩
    intro d hd dv
    have le := Nat.le_of_dvd (by omega) dv
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · exact eq
    obtain ⟨k,hk,e⟩ := ih d lt hd
    exact (no ⟨k,hk,Nat.dvd_trans e dv⟩).elim

theorem iterCongr {p q f g} (a : f ≈β g) (b : p ≈β q) (k : Nat) :
    times f p k ≈β times g q k := by
  induction k with
  | zero => exact b
  | succ _ ih => exact a.app ih

theorem iterSub (s f p k) :
    sub s (times f p k) = times (sub s f) (sub s p) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [times,sub,ih,times]

theorem iterAdd (f p n m) :
    times f p (n+m) = times f (times f p n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,times,ih,times]

def Returns (f p : T) (n : Nat) := p ≈β times f p n

theorem Returns.mul {f p n m} (h : Returns f p n) (dv : n ∣ m) : Returns f p m := by
  obtain ⟨j,rfl⟩ := dv
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    unfold Returns
    rw [Nat.mul_succ,iterAdd]
    exact Conv.trans h (iterCongr (.refl _) ih _)

/-- One simultaneous positive return time on the rows that return. -/
theorem commonReturn {α : Type} (f p : α → T) (ss : List α) :
    ∃ m : Nat, 0 < m ∧ ∀ s ∈ ss, ∀ k : Nat, 0 < k →
      Returns (f s) (p s) k → Returns (f s) (p s) m := by
  induction ss with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons t ts ih =>
    obtain ⟨m,hm,ret⟩ := ih
    by_cases yes : ∃ j : Nat, 0 < j ∧ Returns (f t) (p t) j
    · obtain ⟨j,hj,e⟩ := yes
      refine ⟨m*j,Nat.mul_pos hm hj,?_⟩
      intro s hs k hk h
      rcases List.mem_cons.mp hs with rfl | u
      · exact e.mul (Nat.dvd_mul_left ..)
      · exact (ret s u k hk h).mul (Nat.dvd_mul_right ..)
    · refine ⟨m,hm,?_⟩
      intro s hs k hk h
      rcases List.mem_cons.mp hs with rfl | u
      · exact (yes ⟨k,hk,h⟩).elim
      · exact ret s u k hk h

theorem primeMatch {α : Type} (f p : α → T) (ss : List α) :
    ∃ k, Prime k ∧ ∀ s ∈ ss, Returns (f s) (p s) 1 ↔ Returns (f s) (p s) k := by
  obtain ⟨m,hm,ret⟩ := commonReturn f p ss
  obtain ⟨k,pr,dv⟩ := primeFactor (m+1) (by omega)
  refine ⟨k,pr,?_⟩
  intro s hs
  refine ⟨fun h => h.mul (Nat.one_dvd _),?_⟩
  intro h
  have e := ret s hs k (Nat.lt_of_lt_of_le (by decide : 0 < 2) pr.1) h
  exact Conv.trans (h.mul dv) ((Conv.refl _).app (Conv.symm e))

end FrontierResearch.Period
