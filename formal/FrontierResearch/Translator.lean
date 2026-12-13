import FrontierResearch.Embedding

/-! A closed change of argument, independent of both sides and the
candidate. The same change is injective on closed beta classes. -/
namespace FrontierResearch.Probe
open T Diagram Commands Observe
open Embedding (image)
local infixl:72 " ⬝ " => T.ap

def entries (u : T) (n : Nat) : Env := fun i => image u n (v i)
def translator (d u : T) (n) := lam (via d (table (n+1) (entries u n)))
def residuals (n : Nat) (x : T) := padRow (n+1) (row n x)

theorem residualScope {x} (hx : Closed x) (n i) : Scope n (residuals n x i) := by
  unfold residuals padRow
  split
  · by_cases h : i < n
    · rw [tail h]; exact h
    · rw [show i = n by omega,first hx]; exact widen hx (Nat.zero_le _)
  · simp [ident]

theorem closedMap {d u} (hd : Closed d) (hu : Closed u) (n) :
    Closed (translator d u n) :=
  viaScope hd (tableScope (fun i hi => ⟨widen hu (by decide),(scopeWrap n 1 _).mpr hi⟩))

theorem readMap {n c d u} (hc : Markers (n+1) c) (hu : Closed u)
    (r : Reads (n+1) c d (markers (n+1))) (x) :
    Reads (n+1) c (translator d u n ⬝ x) (fun i => image u n (residuals n x i)) := by
  intro i hi
  apply Conv.trans ((Par.beta (idle _) (idle _)).conv.app (.refl _))
  have h := (viaReads r (entries u n) i hi).inst (one x)
  rw [sub,fixed (hc.closed i hi),entries,image,sub,fixed hu,subWrap,sub] at h
  simp only [residuals,padRow,if_pos hi]
  exact h

/-- The one-body equation gives a commuting square. The two-body
theorem is its pullback along a map that is itself injective. -/
theorem translation {n c} (hc : Markers (n+1) c) :
    ∃ t u, Closed t ∧ Closed u ∧
      (∀ x y, Closed x → Closed y → (t ⬝ x ≈β t ⬝ y ↔ x ≈β y)) ∧
      ∀ x, Closed x → Closed (t ⬝ x) ∧
        (∀ p, CleanBody (n+1) p →
          normalized c p ⬝ (t ⬝ x) ≈β u ⬝ (wrap (n+1) p ⬝ x)) ∧
        Exact (n+1) c x (t ⬝ x) := by
  obtain ⟨u,hu,faithful,act⟩ := Embedding.embedding n
  obtain ⟨d,hd,r⟩ := decoder hc
  let t := translator d u n
  have ht := closedMap hd hu n
  have atFirst {x} (hx : Closed x) : t ⬝ x ⬝ c n ≈β image u n x := by
    have h := readMap hc hu r x n (Nat.lt_succ_self n)
    simp only [residuals,padRow,if_pos (Nat.lt_succ_self n),first hx] at h
    exact h
  refine ⟨t,u,ht,hu,?_,?_⟩
  · intro x y hx hy
    refine ⟨fun h => ?_,fun h => (Conv.refl t).app h⟩
    apply (faithful _ _ (widen hx (Nat.zero_le _)) (widen hy (Nat.zero_le _))).mp
    exact (atFirst hx).symm.trans ((h.app (.refl _)).trans (atFirst hy))
  intro x hx
  have cl := residualScope hx n
  have law {p} (hp : CleanBody (n+1) p) :
      normalized c p ⬝ (t ⬝ x) ≈β image u n (sub (residuals n x) p) :=
    ((normalize hp.1 hc).1.symm.app (.refl _)).trans
      ((readBody hp.1.1 (readMap hc hu r x)).trans (act _ cl p hp.1.2 hp.2))
  refine ⟨⟨ht,hx⟩,?_,?_⟩
  · intro p hp
    apply Conv.trans (law hp)
    rw [residuals,padSame hp.1.1]
    exact (Conv.refl u).app (residual ..).symm
  · intro p q hp hq
    rw [Solves,changeSides (law hp) (law hq),faithful _ _ (substituted cl p) (substituted cl q),
      residuals,padSame hp.1.1,padSame hq.1.1,originalRow]

end FrontierResearch.Probe
