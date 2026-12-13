import FrontierResearch.Labels

/-! An equality query compares one label from each side. On N fixed
rows, the possible sets of matches are N classes and the empty set
at most. Nothing here assumes that β-equality is decidable. -/
namespace FrontierResearch.Existence
open Diagram

theorem pigeon {d r : Nat} {f : Nat → Nat}
    (bound : ∀ i, f i < r)
    (inj : ∀ i j, i < d → j < d → f i = f j → i = j) : d ≤ r := by
  have nd : ((List.range d).map f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j a b lt
    simp only [List.getElem_map,List.getElem_range]
    simp only [List.length_map,List.length_range] at a b
    exact fun e => (Nat.ne_of_lt lt) (inj i j a b e)
  have sub : (List.range d).map f ⊆ List.range r := by
    intro y h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (bound x)
  simpa using nd.length_le_of_subset sub

/-- Name a column by a matching row, or by N if no row matches. -/
theorem digit (N : Nat) (f g : Nat → Nat) :
    ∃ u : Nat → Nat, (∀ a, u a ≤ N) ∧
      ∀ a b, u a = u b → ∀ i, i < N → (f i = g a ↔ f i = g b) := by
  classical
  let hit (a i) := i < N ∧ f i = g a
  let u := fun a => if h : ∃ i, hit a i then Classical.choose h else N
  have spec a : (u a = N ∧ ¬∃ i, hit a i) ∨ hit a (u a) := by
    unfold u
    split
    · exact .inr (Classical.choose_spec (by assumption))
    · exact .inl ⟨rfl,by assumption⟩
  refine ⟨u,fun a => (spec a).elim (fun h => Nat.le_of_eq h.1) (fun h => Nat.le_of_lt h.1),?_⟩
  intro a b eq i hi
  rcases spec a with h|h <;> rcases spec b with j|j
  · exact iff_of_false (fun e => h.2 ⟨i,hi,e⟩) (fun e => j.2 ⟨i,hi,e⟩)
  · have := j.1; have := h.1; omega
  · have := h.1; have := j.1; omega
  · exact iff_of_eq (congrArg (f i = ·) (h.2.symm.trans ((congrArg f eq).trans j.2)))

/-- The complete column at all k probes fits in k base-(N+1) digits. -/
theorem columns {α : Type} (N : Nat) (ss : List α) (f g : α → Nat → Nat) :
    ∃ u : Nat → Nat, (∀ a, u a < (N+1)^ss.length) ∧
      ∀ a b, u a = u b → ∀ i, i < N → ∀ s ∈ ss, (f s i = g s a ↔ f s i = g s b) := by
  induction ss with
  | nil => exact ⟨fun _ => 0,by simp,by simp⟩
  | cons s ss ih =>
    obtain ⟨u,bound,same⟩ := ih
    obtain ⟨v,small,here⟩ := digit N (f s) (g s)
    refine ⟨fun a => v a + (N+1)*u a,?_,?_⟩
    · intro a
      dsimp only
      rw [List.length_cons,Nat.pow_succ,Nat.mul_comm ((N+1)^ss.length)]
      have k := Nat.mul_le_mul_left (N+1) (Nat.succ_le_of_lt (bound a))
      rw [Nat.mul_succ] at k
      have := small a
      omega
    · intro a b e i hi t ht
      have ha : v a < N+1 := Nat.lt_succ_of_le (small a)
      have hb : v b < N+1 := Nat.lt_succ_of_le (small b)
      rcases List.mem_cons.mp ht with rfl|h
      · apply here a b _ i hi
        simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
          using congrArg (· % (N+1)) e
      · apply same a b _ i hi t h
        simpa only [Nat.add_mul_div_left _ _ (Nat.succ_pos N),Nat.div_eq_of_lt ha,
          Nat.div_eq_of_lt hb,Nat.zero_add] using congrArg (· / (N+1)) e

/-- If the answers determine each incidence bit, there must be enough columns. -/
theorem capacity {α : Type} (N : Nat) (ss : List α) (f g : α → Nat → T)
    (h : ∀ (a b i : Nat), i < N →
      (∀ s ∈ ss, f s i ≈β g s a ↔ f s i ≈β g s b) → a.testBit i = b.testBit i) :
    2^N ≤ (N+1)^ss.length := by
  obtain ⟨u,e,j⟩ := columns N ss (fun s i => name (f s i)) (fun s i => name (g s i))
  apply pigeon e
  intro a b ha hb eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < N
  · exact h a b i hi fun s hs => names.symm.trans ((j a b eq i hi s hs).trans names)
  · have r := Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha r),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb r)]

theorem large (k : Nat) : ∃ N : Nat, (N+1)^k < 2^N := by
  let d := (k+2)+k
  have x : d+1 < 2^(k+2) := by
    have h := Nat.lt_two_pow_self (n:=k+1)
    rw [Nat.pow_succ 2 (k+1)]
    unfold d
    omega
  have y : (d+1)*k < 2^d := by
    have e := Nat.mul_lt_mul_of_lt_of_le x (Nat.le_of_lt (Nat.lt_two_pow_self (n:=k))) (Nat.two_pow_pos k)
    rwa [← Nat.pow_add] at e
  refine ⟨2^d,Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (m:=2^(d+1)) ?_ k) ?_⟩
  · rw [Nat.pow_succ]; have := Nat.two_pow_pos d; omega
  · rw [← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) y

end FrontierResearch.Existence
