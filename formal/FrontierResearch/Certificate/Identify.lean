import FrontierResearch.Certificate.Bare
import FrontierResearch.Fixed

/-! A second test detects equality after eliminating the last
variable by a neutral template. Below, wk inserts the unused slot. -/
namespace FrontierResearch.Negative
open T Diagram Universal Trace Observe Existence Information
local infixl:72 " ⬝ " => T.ap

theorem height {i r} (e : Occurs i r) (s : Env) : ht (s i) ≤ ht (sub s r) := by
  induction r generalizing s i with
  | v j => cases (show i = j from e); exact Nat.le_refl _
  | lam r ih =>
    have a := ih (i:=i+1) e (ext s)
    rw [ext,htRen] at a
    exact Nat.le_succ_of_le a
  | ap r t ih jh =>
    rw [sub,ht]
    rcases e with a|a
    · exact Nat.le_succ_of_le (Nat.le_trans (ih a _) (Nat.le_max_left ..))
    · exact Nat.le_succ_of_le (Nat.le_trans (jh a _) (Nat.le_max_right ..))

/-- A finite tree cannot contain a copy of itself strictly below its root. -/
theorem only {r p} (h : r ≠ v 0) (e : sub (one p) r = p) : r = wk p := by
  have no : ¬ Occurs 0 r := by
    intro a
    have lt : ht p < ht (sub (one p) r) := by
      cases r with
      | v i => exact (h (congrArg v (show 0 = i from a).symm)).elim
      | ap u v =>
        rw [sub,ht]
        rcases a with b|b
        · exact Nat.lt_succ_of_le (Nat.le_trans (height b (one p)) (Nat.le_max_left ..))
        · exact Nat.lt_succ_of_le (Nat.le_trans (height b (one p)) (Nat.le_max_right ..))
      | lam t =>
        have j := height (i:=1) (r:=t) a (ext (one p))
        rw [ext,htRen] at j
        exact Nat.lt_succ_of_le j
    exact (Nat.lt_irrefl _ (e ▸ lt))
  obtain ⟨t,rfl⟩ := absent.mp no
  rw [dropWk] at e
  rw [e]

theorem eliminate {m c p} (hc : Markers (m+1) c) (hp : Input m p) :
    ∃ s, CleanDeed s ∧ ∀ u w, Input (m+1) u → Input (m+1) w →
      (oracle c u w s ↔ sub (one p) u = sub (one p) w) := by
  let a : Env := fun i => sub (labels 0) (one p i)
  have ca (i) (_ : i < m+1) : Closed (a i) := by
    cases i with
    | zero => exact scopeSub hp.1 (fun _ _ => tagClosed _)
    | succ i => exact tagClosed _
  obtain ⟨s,d,g⟩ := realize hc a ca
  have norm {r} (h : Input (m+1) r) : Normal (sub (one p) r) := by
    apply subNormal h.2.2 h.1
    intro i _
    cases i with
    | zero => exact hp.2
    | succ i => exact ⟨by simp [one,Head],trivial⟩
  refine ⟨s,d,?_⟩
  intro u w hu hw
  have nu := norm hu
  have nw := norm hw
  have t := Sharp.oneTag (p:=sub (one p) u) (q:=sub (one p) w)
    ⟨_,.refl _,nu⟩ ⟨_,.refl _,nw⟩ 0
  rw [subSub,subSub] at t
  exact (g u w hu hw).trans (t.symm.trans ⟨uniqueNF nu nw,by rintro e; rw [e]; exact .refl _⟩)

theorem admissible {m p} (h : CleanBody m p) :
    Domain (m+1) (v 0) (wk p) ∧ wk p ≠ v 0 := by
  have diff (q) : wk q ≠ v 0 := by cases q <;> simp [wk]
  have z : rootEta (wk p) = 0 := by
    apply (rootZero _).mpr
    intro f e
    cases p with
    | ap u t => exact diff t (ap.inj e).2
    | _ => contradiction
  have good : CleanInput (m+1) (wk p) := by
    refine ⟨⟨scopeRen h.1.1 (fun _ j => Nat.succ_lt_succ j),
      renHead h.1.2.1 _,renNormal h.1.2.2 _⟩,(countZero _).mp ?_⟩
    rw [countWrap z]
    exact (countZero _).mpr (freeRen h.2 _)
  refine ⟨⟨⟨by simp [Input,Neutral,Head],(countZero _).mp ?_⟩,good⟩,diff p⟩
  rw [countWrap (by rfl)]; rfl

theorem isolate {m c p} (hc : Markers (m+1) c) (hp : CleanBody m p) :
    ∃ s t, CleanDeed s ∧ CleanDeed t ∧
      ∀ u w, Domain (m+1) u w →
        (Short (oracle c (v 0) (wk p)) (oracle c u w) [s,t] ↔
         (u = v 0 ∧ w = wk p) ∨ (w = v 0 ∧ u = wk p)) := by
  obtain ⟨⟨a,b⟩,ne⟩ := admissible hp
  obtain ⟨s,ds,f⟩ := bare hc
  obtain ⟨t,dt,g⟩ := eliminate hc hp.1
  refine ⟨s,t,ds,dt,?_⟩
  intro u w h
  have no : ¬ oracle c (v 0) (wk p) s := fun j => ne ((f _ _ a.1 b.1).mp j |>.mp rfl)
  have yes : oracle c (v 0) (wk p) t := (g _ _ a.1 b.1).mpr (dropWk p p).symm
  constructor
  · intro same
    have split : ¬ (u = v 0 ↔ w = v 0) := fun iff =>
      no ((same s (by simp) ds.1.1).mpr ((f _ _ h.1.1 h.2.1).mpr iff))
    have e := (g _ _ h.1.1 h.2.1).mp ((same t (by simp) dt.1.1).mp yes)
    by_cases l : u = v 0
    · rw [l] at e
      exact .inl ⟨l,only (fun r => split (iff_of_true l r)) e.symm⟩
    · have r := Classical.byContradiction fun j => split (iff_of_false l j)
      rw [r] at e
      exact .inr ⟨r,only l e⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) z _ _
    · exact Iff.rfl
    · exact ⟨Conv.symm,Conv.symm⟩

end FrontierResearch.Negative
