import FrontierResearch.OpenInputs.Guard
import FrontierResearch.Sharp

/-! A single occurrence outside the input context. No term in the input
context is assumed closed, and no eta condition is used. -/
namespace FrontierResearch.OpenInputs
open T Sharp
local infixl:72 " ⬝ " => T.ap

theorem refillRow (n x) :
    fill (n+1) (row n x) (fun i => v (i+n)) = row n x := by
  funext i
  by_cases h : i < n+1
  · exact slot h _ _
  · obtain ⟨j,e⟩ : ∃ j, i = j+(n+1) := ⟨i-(n+1),by omega⟩
    rw [e,fillAbove,rowAbove]

/-- Instantiate the one free name to unpack the tuple, moving the
parameters past the fresh variables. -/
def reopen (k n : Nat) : Env :=
  fun i => if i = k then table n v else v (i+n)

theorem reopened {k n p c x u} (hp : Scope k (wrap (n+1) p))
    (hc : Markers (n+1) c) (hu : Closed u)
    (r : Reads (n+1) c (u ⬝ table n v) (row n x)) :
    sub (reopen k n) (code (n+1) c (wrap (n+1) p) ⬝ (u ⬝ v k)) ≈β
      sub (row n x) p := by
  apply Conv.trans ((evalCode ..).inst _)
  rw [subFeed,agree hp (s:=reopen k n) (q:=fun i => v (i+n))
    (fun i hi => if_neg (Nat.ne_of_lt hi))]
  have e := plug (n+1) p (fun i => v (i+n)) (row n x)
  rw [refillRow] at e
  refine (feedEq (.refl _) ?_).trans e
  intro i hi
  simp only [sub,fixed hu,fixed (hc.closed i hi)]
  rw [show reopen k n k = table n v from if_pos rfl]
  exact r i hi

/-- The closed factor can be chosen before both inputs. Only the index k
of the free variable depends on the surrounding parameter context. -/
theorem oneFresh {n c x} (hc : Markers (n+1) c) (hx : Closed x) :
    ∃ u, Closed u ∧ ∀ k,
      (u ⬝ v k) ⬝ c n ≈β x ∧
      ∀ p q, Scope k (wrap (n+1) p) → Scope k (wrap (n+1) q) →
        (Solves (wrap (n+1) p) (wrap (n+1) q) x ↔
         Rows.Enc (n+1) c p q (u ⬝ v k)) := by
  obtain ⟨d,hd,r⟩ := Observe.decoder hc
  let t := Sharp.test n d x
  let u := reader n t
  have ht : Scope n t := viaScope hd (rowScope hx n)
  have hu : Closed u := readerClosed ht
  have reads : Reads (n+1) c t (row n x) := viaReads r _
  have back : Reads (n+1) c (u ⬝ table n v) (row n x) :=
    fun i hi => ((unpack ht).app (.refl _)).trans (reads i hi)
  refine ⟨u,hu,fun k => ?_⟩
  have start : (u ⬝ v k) ⬝ c n ≈β x := by
    let a : Env := fun i => v k ⬝ markers n i
    have expand : u ⬝ v k ≈β sub a t := by
      apply Conv.trans (Par.beta (idle _) (idle _)).conv
      rw [subSub]
      apply subCongr ht
      intro i hi
      simp only [tapped,sub,one,fixed (selectorClosed hi)]
      exact .refl _
    have h := (reads n (by omega)).inst a
    rw [sub,fixed (hc.closed n (by omega)),first hx,fixed hx] at h
    exact (expand.app (.refl _)).trans h
  refine ⟨start,fun p q hp hq => ⟨fun h => necessary h start,fun h => ?_⟩⟩
  have e := (changeSides (reopened hp hc hu back) (reopened hq hc hu back)).mp
    (Conv.inst h (reopen k n))
  exact (changeSides (residual ..) (residual ..)).mpr ((wrap_iff ..).mpr e)

end FrontierResearch.OpenInputs
