import FrontierResearch.ProbeBinary

/-! A deed can execute an arbitrary closed probe on any marker for
which a fixed list of arguments produces I. Equality throughout is β. -/
namespace FrontierResearch.DeedProbe
open T Probe Rows Diagram Universal
local infixl:72 " ⬝ " => T.ap

/-- Delay a closed program using a fresh formal argument. -/
def delay (s : T) := lam (freeze 0 s)

theorem delaySafe {s} (hs : Closed s) : Probe.Safe (delay s) := by
  obtain ⟨c,n⟩ := frozen (d:=0) (Plotkin.bigger hs 1) (by decide)
  refine ⟨c,n,(countZero _).mp (cleanFreeze 0 s),?_⟩
  intro f
  cases s <;> simp [freeze,compile]

theorem force {s} (hs : Closed s) : delay s ⬝ ident ≈β s := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  have e := thaw (d:=0) (s:=one ident) (.refl _) s
  rwa [fixed hs] at e

/-- All the arguments are already normal. The final argument is
the original input, also used as the head of the body. -/
def wrapProbe (xs : List T) (s : T) :=
  lam (stack (v 0) xs ⬝ delay s ⬝ ident ⬝ v 0)

theorem safeI : Probe.Safe ident := by simp [Probe.Safe,Closed,ident]

theorem isDeed {s xs} (hs : Closed s) (h : ∀ x ∈ xs, Probe.Safe x) :
    Deed (wrapProbe xs s) ∧ EtaFree (wrapProbe xs s) := by
  have a := cleanStack (m:=1) (t:=v 0) (by simp [CleanBody,Input,Neutral,Head]) xs h
  have b := cleanStack a [delay s,ident] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact delaySafe hs
    · exact safeI)
  have left (ys) {p} (hp : Occurs 0 p) : Occurs 0 (stack p ys) := by
    induction ys generalizing p with
    | nil => exact hp
    | cons _ _ ih => exact ih (.inl hp)
  refine ⟨⟨⟨b.1.1,Nat.zero_lt_succ _⟩,_,rfl,by simp [Head],b.1.2.1,b.1.2.2,trivial⟩,
    (Observe.etaAbs _).mpr ⟨⟨b.2,trivial⟩,?_⟩⟩
  intro f hf
  rw [← (ap.inj hf).1]
  exact .inl (.inl (left xs (p:=v 0) rfl))

theorem run {s xs t} (hs : Closed s) (h : ∀ x ∈ xs, Probe.Safe x)
    (e : stack t xs ≈β ident) : wrapProbe xs s ⬝ t ≈β s ⬝ t := by
  have same : xs.map (sub (one t)) = xs := by
    exact List.map_congr_left (g:=id) (fun x hx => fixed (h x hx).1 _) |>.trans (List.map_id _)
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,stackMap,same,fixed (delaySafe hs).1,fixed safeI.1,one]
  exact ((((e.app (.refl _)).trans (identity _)).app (.refl _)).trans (force hs)).app (.refl _)

/-- One list serves every closed program at all marked positions. -/
def Resets (m : Nat) (c : Env) (xs : List T) :=
  (∀ x ∈ xs, Probe.Safe x) ∧ ∀ i, i < m → stack (c i) xs ≈β ident

theorem readingsEq {m c xs s} (g : Resets m c xs) (hs : Closed s) :
    Reads m c (wrapProbe xs s) (readings s c) :=
  fun i hi => run hs g.1 (g.2 i hi)

/-- The encoded equation sees a probe only through its marker readings. -/
theorem sameBit {m c xs s p q} (hc : Markers m c) (g : Resets m c xs) (hs : Closed s)
    (hp : Input m p) (hq : Input m q) :
    Solves (normalized c p) (normalized c q) (wrapProbe xs s) ↔
    Solves (normalized c p) (normalized c q) s :=
  (codes hc hp hq _).symm.trans
    ((encoded hp hq (readingsEq g hs)).trans (Probe.answer hc hp hq s).symm)

end FrontierResearch.DeedProbe
