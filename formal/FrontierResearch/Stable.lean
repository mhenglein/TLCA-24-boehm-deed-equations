import FrontierResearch.Fixed
namespace FrontierResearch
open T

/-- Earlier criterion. The stronger oneTag makes both height hypotheses redundant. -/
theorem stableTest {p q u w k} (a : p ≈β u) (b : q ≈β w)
    (nu : Normal u) (nw : Normal w) (_hu : ht u ≤ k) (_hw : ht w ≤ k) :
    p ≈β q ↔ sub (labels k) p ≈β sub (labels k) q :=
  Sharp.oneTag ⟨u,a,nu⟩ ⟨w,b,nw⟩ k

theorem oneClosed {n p q c s x u w k} (hp : Scope (n+1) p) (hq : Scope (n+1) q)
    (hc : ∀ i, i < n+1 → Closed (c i)) (h : Reads (n+1) c s (row n x))
    (a : sub (row n x) p ≈β u) (b : sub (row n x) q ≈β w)
    (nu : Normal u) (nw : Normal w) (hu : ht u ≤ k) (hw : ht w ≤ k) :
    Solves (wrap (n+1) p) (wrap (n+1) q) x ↔
    Solves (code (n+1) c (wrap (n+1) p)) (code (n+1) c (wrap (n+1) q)) (sub (labels k) s) := by
  have j := stableTest ((readBody hp h).trans a) ((readBody hq h).trans b) nu nw hu hw
  simp only [sub,fixed (codeClosed hp hc),fixed (codeClosed hq hc)] at j
  exact (generic hp hq h).trans j

theorem tagCollision :
    sub (labels 0) (v 0) = sub (labels 0) (tag 0) ∧ ¬ (v 0 ≈β tag 0) := by
  refine ⟨(fixed (tagClosed 0) _).symm,?_⟩
  rintro ⟨_,_,_,l,r⟩
  have g : ∀ {p q n}, (∀ t, Par p t → t = p) → Run n p q → q = p := by
    intro p q n e h
    induction h with
    | nil => rfl
    | step a _ ih => cases e _ a; exact ih e
  have := (g (by intro t h; cases h; rfl) l).symm.trans (g (fun _ => tagStill) r)
  contradiction

end FrontierResearch
