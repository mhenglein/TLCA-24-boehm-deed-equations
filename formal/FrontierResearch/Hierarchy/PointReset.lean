import FrontierResearch.Hierarchy.PointFork

/-! Compile the chosen variable into a call with a second field.
For a selected head this field becomes the placeholder. Every
other field has a reading. The delay is never applied in the
normal template supplied to the necessary rule. -/
namespace FrontierResearch.Hierarchy.Fork
open T Rows Trace Plotkin Interpolate
open Probe (stack stackMap stackCongr stackJoin)
local infixl:72 " ⬝ " => T.ap

def pad (k : Nat) := wrap (2*k) ident
def rest (k m : Nat) := List.replicate m (pad k) ++ List.replicate (2*k) ident
def trial (n k m : Nat) (t) := stack t (rest k m) ⬝ v (n+2) ⬝ ident
def proxy (n k : Nat) := lam (v (n+1) ⬝ v 0 ⬝ trial (n+1) k k (v 0))

variable {n m k i j : Nat} {p q t r s : T} {σ : Env} {b : Bool}

theorem always (h : t ∈ rest k m) : Probe.Safe t := by
  rcases List.mem_append.mp h with a|a
  · rw [(List.mem_replicate.mp a).2]; exact DeedProbe.safeConst _
  · rw [(List.mem_replicate.mp a).2]; exact DeedProbe.safeI

theorem subTrial (a : σ (n+2) = v (i+2)) (k m t) :
    sub σ (trial n k m t) = trial i k m (sub σ t) := by
  have e : (rest k m).map (sub σ) = rest k m :=
    List.map_congr_left (g:=id) (fun _ h => fixed (always h).1 _) |>.trans (List.map_id _)
  simp only [trial,sub,stackMap,e,a,fixed DeedProbe.safeI.1]

theorem trialCongr (n k m) (e : p ≈β q) : trial n k m p ≈β trial n k m q :=
  ((stackCongr e _).app (.refl _)).app (.refl _)

theorem trialNext (n k m t) : trial n k (m+1) t = trial n k m (t ⬝ pad k) := by
  rw [trial,rest,List.replicate_succ]; rfl

theorem proxyAt (n k t) :
    proxy n k ⬝ t ≈β v n ⬝ t ⬝ trial n k k t := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [sub,sub,subTrial (n:=n+1) (i:=n) (σ:=one t) rfl]
  exact .refl _

theorem proxyRen (n k) : wk (proxy n k) = proxy (n+1) k := by
  have e (t : T) : ren (up Nat.succ) (stack t (rest k k)) =
      stack (ren (up Nat.succ) t) (rest k k) := by
    suffices ∀ xs, (∀ y ∈ xs, Closed y) → ∀ z,
        ren (up Nat.succ) (stack z xs) = stack (ren (up Nat.succ) z) xs from
      this _ (fun _ h => (always h).1) _
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons y ys ih =>
      intro g z
      change ren _ (stack (z ⬝ y) ys) = stack _ ys
      rw [ih (fun _ h => g _ (List.mem_cons_of_mem _ h)),ren,fixedRen (g y (by simp))]
  simp only [wk,proxy,trial,ren,e,fixedRen DeedProbe.safeI.1]
  rfl

theorem wide (i) : Render n (wrap i ident) (wrap i ident) (wrap i ident) := by
  have e := DeedProbe.safeConst i
  exact ⟨Safe.plain e.1 e.2.1,.plain (Diagram.widen e.1 (Nat.zero_le _)),
    by rw [fixed e.1]; exact .refl _⟩

theorem ready (a : Render n t p q) (f : Open n p) (k m) :
    Render n (trial n k m t) (trial n k m p) (trial n k m q) ∧ Open n (trial n k m p) := by
  have aux (xs) (h : ∀ x ∈ xs, Probe.Safe x) :
      Render n (stack t xs) (stack p xs) (stack q xs) ∧ Open n (stack p xs) := by
    have e : (List.map (sub (fillMark n)) xs) = xs :=
      List.map_congr_left (g:=id) (fun _ g => fixed (h _ g).1 _) |>.trans (List.map_id _)
    have both : Read n (stack p xs) (stack q xs) ∧ Open n (stack p xs) := by
      clear e
      have run : ∀ y z, Read n y z → Open n y →
          Read n (stack y xs) (stack z xs) ∧ Open n (stack y xs) := by
        induction xs with
        | nil => exact fun _ _ i l => ⟨i,l⟩
        | cons x xs ih =>
          have g := h x (by simp)
          intro y z i l
          exact ih (fun _ t => h _ (List.mem_cons_of_mem _ t)) _ _
            (i.app (.plain (Diagram.widen g.1 (Nat.zero_le _)))) (l.app (Safe.plain g.1 g.2.1))
      exact run _ _ a.read f
    exact ⟨⟨both.2.1,both.1,by rw [stackMap,e]; exact stackCongr a.agree _⟩,both.2⟩
  obtain ⟨z,w⟩ := aux (rest k m) (fun _ g => always g)
  have j : Render n (v (n+2)) (v (n+2)) (v (n+2)) :=
    .var (by omega) (by unfold Ordinary; omega)
  exact ⟨(z.app w j).app (w.app j.safe) (wide 0), (w.app j.safe).app (wide 0).safe⟩

theorem rendered (n k) : Render n (proxy n k) (proxy n k) (eta (v n)) := by
  have l : Render (n+1) (v 0) (v 0) (v 0) := .var (by omega) (by simp [Ordinary])
  have w := (ready l (.var (by omega) (by omega)) k k).1
  apply Render.abs
  have z : Open (n+1) (v (n+1)) := Open.var (by omega) (by omega)
  refine ⟨((z.app l.safe).app w.safe).1,.first l.read w.read,?_⟩
  rw [sub,sub,fillVar (n:=n+1) (by omega),fillVar (n:=n+1) (by omega)]
  exact (Conv.refl _).app w.agree

/-- A selected field uses just the second marker. -/
def Field (n : Nat) (t : T) (b : Bool) :=
  ∃ p, Safe n p ∧ sub (fillMark n) p ≈β t ∧
    (if b then p = v (n+1) else ∃ q, Read n p q)

theorem Field.ofRead (a : Render n t p q) : Field n t false :=
  ⟨p,a.safe,a.agree,⟨q,a.read⟩⟩

theorem Field.change (a : Field n p b) (e : p ≈β q) : Field n q b := by
  obtain ⟨t,c,g,r⟩ := a
  exact ⟨t,c,g.trans e,r⟩

theorem clearField (a : m ≤ i) (g : i ≤ 2*k) :
    Field n (trial n k m (wrap i ident)) true := by
  have h : stack (wrap i ident) (rest k m) ≈β ident := by
    rw [rest,stackJoin]
    apply DeedProbe.discard
    · simpa
    · simp; omega
  have c := ((h.app (Conv.refl (v (n+2)))).trans (Rows.identity _)).app (Conv.refl ident)
  exact ⟨v (n+1),Safe.var (by omega),by simpa [fillMark,put,trial] using c.symm,rfl⟩

def choice (n) (b : Bool) := v (if b then n+1 else n)

theorem fire (a : Render n t p q) (w : Field n (trial n k k t) b) :
    ∃ z, Render n (proxy n k ⬝ t) z (choice n b ⬝ q) ∧ Open n z := by
  obtain ⟨y,l,g,h⟩ := w
  have j := ((Open.var (i:=n) (n:=n) (by omega) (by omega)).app a.safe).app l
  refine ⟨_,⟨j.1,?_,?_⟩,j⟩
  · cases b with
    | false =>
      obtain ⟨_,d⟩ := h
      exact .first a.read d
    | true =>
      have e : y = v (n+1) := h
      rw [e]
      exact .second a.read
  · rw [sub,sub,fillVar (by omega)]
    exact (((Conv.refl _).app a.agree).app g).trans (proxyAt ..).symm

theorem proxyField (n k m) : Field n (trial n k (m+1) (proxy n k)) false := by
  rw [trialNext]
  obtain ⟨p,a,g⟩ := fire (wide (n:=n) (2*k)) (clearField (k:=k) (by omega) (Nat.le_refl _))
  exact .ofRead (ready a g k m).1

end FrontierResearch.Hierarchy.Fork
