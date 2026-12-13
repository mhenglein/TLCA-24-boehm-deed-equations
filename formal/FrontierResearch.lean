import FrontierResearch.Rows
import FrontierResearch.Limits
import FrontierResearch.Stable
namespace FrontierResearch
open T

/-- Precompose a table with a closed map from markers to projections. -/
def via (d t : T) := lam (ap (ren Nat.succ t) (ap (ren Nat.succ d) (v 0)))

theorem viaReads {m d c} (r : Reads m c d (markers m)) (a) :
    Reads m c (via d (table m a)) a := by
  intro i hi
  unfold via
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,subRen,one,subId]
  exact ((Conv.refl _).app (r i hi)).trans (dispatch m a i hi)

theorem viaScope {d t n} (hd : Closed d) (ht : Scope n t) : Scope n (via d t) :=
  ⟨scopeRen ht (fun _ j => Nat.succ_lt_succ j),
    scopeRen hd (by intros; omega), Nat.zero_lt_succ _⟩

/-- An explicit per-proof-size threshold. Idle parallel steps are allowed. -/
def threshold (p q : T) (i j : Nat) := max (bound i (ht p)) (bound j (ht q))
def Certificate (f g s : T) :=
  ∃ i j, let k := threshold (ap f s) (ap g s) i j
         Join i j (ap f (sub (labels k) s)) (ap g (sub (labels k) s))

theorem certificate_iff {f g s} (hf : Closed f) (hg : Closed g) :
    Solves f g s ↔ Certificate f g s := by
  have e (k i j) : Join i j (ap f (sub (labels k) s)) (ap g (sub (labels k) s)) ↔
      Join i j (sub (labels k) (ap f s)) (sub (labels k) (ap g s)) := by
    simp only [sub,fixed hf,fixed hg]
  constructor
  · rintro ⟨i,j,_,l,r⟩
    exact ⟨i,j,(e _ i j).mpr ⟨_,l.inst _,r.inst _⟩⟩
  · rintro ⟨i,j,h⟩
    exact ⟨i,j,largeTest (Nat.le_max_left ..) (Nat.le_max_right ..) ((e _ i j).mp h)⟩

/-- Main result for a given finite decoder. No normalization of x is required. -/
theorem deedCriterion {n p q x c d}
    (hp : Input (n+1) p) (hq : Input (n+1) q) (hx : Closed x)
    (hc : Markers (n+1) c) (hd : Closed d) (r : Reads (n+1) c d (markers (n+1))) :
    let f := wrap (n+1) p
    let g := wrap (n+1) q
    let df := code (n+1) c f
    let dg := code (n+1) c g
    let s := via d (table (n+1) (row n x))
    (∀ a : Env, (∀ i, Closed (a i)) → Closed (sub a s)) ∧
    (Solves f g x ↔ Solves df dg s) ∧
    (Solves f g x ↔ UniformTests df dg s) ∧
    (Solves f g x ↔ Certificate df dg s) := by
  have h := viaReads r (row n x)
  have j := generic hp.1 hq.1 h
  exact ⟨fun a ha => scopeSub (viaScope hd (rowScope hx n)) (fun i _ => ha i),j,
    closedTests hp.1 hq.1 hc.closed h, j.trans
      (certificate_iff (codeClosed hp.1 hc.closed) (codeClosed hq.1 hc.closed))⟩

theorem identityDecoder (m) : Closed ident ∧ Reads m (markers m) ident (markers m) :=
  ⟨by simp [Closed,ident],fun _ _ => (Par.beta (idle _) (idle _)).conv⟩

end FrontierResearch
