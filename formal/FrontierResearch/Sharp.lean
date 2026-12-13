import FrontierResearch.Criteria

namespace FrontierResearch
open T

/-- Convertibly equal entries suffice on the actual support of t. -/
theorem subCongr {n t} {s r : Env} (ht : Scope n t)
    (e : ∀ i, i < n → s i ≈β r i) : sub s t ≈β sub r t := by
  induction t generalizing n s r with
  | v => exact e _ ht
  | ap _ _ f a => exact (f ht.1 e).app (a ht.2 e)
  | lam _ ih =>
    apply Conv.abs
    apply ih ht
    intro i hi
    cases i with
    | zero => exact .refl _
    | succ i => exact (e i (by omega)).map (ren Nat.succ) (fun h => h.rename _)

namespace Sharp

/-- Bind all the projection calls and supply their common argument exactly once. -/
def reader (n : Nat) (s : T) := lam (sub (tapped (markers n)) s)

theorem readerClosed {n s} (hs : Scope n s) : Closed (reader n s) := by
  apply scopeSub (m:=1) hs
  intro i hi
  have h := selectorClosed hi
  refine ⟨Nat.zero_lt_succ _,?_⟩
  simpa [fixedRen h] using scopeRen (r:=id) (m:=1) h (by intros; omega)

theorem unpack {n s} (hs : Scope n s) : ap (reader n s) (table n v) ≈β s := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subSub]
  refine Conv.trans (subCongr (r:=v) hs ?_) (by rw [subId]; exact .refl _)
  intro i hi
  simp only [tapped, sub, one, fixed (selectorClosed hi)]
  exact dispatch n v i hi

/-- A single free occurrence suffices, irrespective of the size of the open test. -/
theorem compress {f g s n} (hf : Closed f) (hg : Closed g) (hs : Scope n s) :
    Solves f g s ↔ Solves f g (ap (reader n s) (v 0)) := by
  have h := readerClosed hs
  constructor
  · intro j
    have l := Conv.inst j (fun i => ap (v 0) (markers n i))
    simp only [sub,fixed hf,fixed hg] at l
    have e : ap (reader n s) (v 0) ≈β sub (tapped (markers n)) s := by
      apply Conv.trans (Par.beta (idle _) (idle _)).conv
      rw [subSub]
      apply subCongr hs
      intro i hi
      simp only [tapped,sub,one,fixed (selectorClosed hi)]
      exact .refl _
    exact (changeSides ((Conv.refl f).app e) ((Conv.refl g).app e)).mpr l
  · intro j
    have l := Conv.inst j (one (table n v))
    simp only [sub,one,fixed hf,fixed hg,fixed h] at l
    exact (changeSides ((Conv.refl f).app (unpack hs)) ((Conv.refl g).app (unpack hs))).mp l

def test (n : Nat) (d x : T) := via d (table (n+1) (row n x))

theorem oneFree {n c x d} (hc : Markers (n+1) c) (hx : Closed x)
    (hd : Closed d) (r : Reads (n+1) c d (markers (n+1))) :
    let t := reader n (test n d x)
    Closed t ∧ ∀ p q, Input (n+1) p → Input (n+1) q →
      (Solves (wrap (n+1) p) (wrap (n+1) q) x ↔
       Solves (code (n+1) c (wrap (n+1) p)) (code (n+1) c (wrap (n+1) q)) (ap t (v 0))) := by
  have hs := viaScope hd (rowScope hx n)
  refine ⟨readerClosed hs,fun p q hp hq => ?_⟩
  exact (generic hp.1 hq.1 (viaReads r (row n x))).trans
    (compress (codeClosed hp.1 hc.closed) (codeClosed hq.1 hc.closed) hs)

end Sharp
end FrontierResearch
