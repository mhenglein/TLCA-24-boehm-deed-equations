import FrontierResearch.Classification
import FrontierResearch.DeedProbe.Answer
import FrontierResearch.Sharp

/-! The price of restricting the syntax of observations. In this file
m and n are the actual lengths. The free variable in an open test is
a single occurrence, not merely a name that may occur many times. -/
namespace FrontierResearch.Information
open T Diagram Probe Universal DeedProbe
local infixl:72 " ⬝ " => T.ap

def CleanDeed (s : T) := Deed s ∧ EtaFree s

/-- Below λz the operator f can refer only to z. Thus v 1 occurs
exactly once free, and the final v 0 is bound. -/
def OneFree (s : T) :=
  Normal s ∧ EtaFree s ∧ ∃ f, Scope 1 f ∧ s = lam (f ⬝ v 1 ⬝ v 0)

def openTest (xs : List T) (u : T) :=
  lam (stack (v 0) xs ⬝ delay u ⬝ ident ⬝ v 1 ⬝ v 0)

theorem shape {xs u} (h : ∀ x ∈ xs, Probe.Safe x) (hu : Closed u) :
    OneFree (openTest xs u) := by
  have a := cleanStack (m:=1) (t:=v 0) (by simp [CleanBody,Input,Neutral,Head]) xs h
  have b := cleanStack a [delay u,ident] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact delaySafe hu
    · exact safeI)
  refine ⟨⟨by simp [Head],⟨b.1.2.1,b.1.2.2,trivial⟩,trivial⟩,
    (Observe.etaAbs _).mpr ⟨⟨⟨b.2,trivial⟩,trivial⟩,?_⟩,_,b.1.1,rfl⟩
  intro f hf
  rw [← (ap.inj hf).1]
  have left (ys) {p} (hp : Occurs 0 p) : Occurs 0 (stack p ys) := by
    induction ys generalizing p with
    | nil => exact hp
    | cons x ys ih => exact ih (.inl hp)
  exact .inl (.inl (.inl (left xs (p:=v 0) rfl)))

theorem openReads {m c xs u} (g : Resets m c xs) (hu : Closed u) :
    Reads m c (openTest xs u) (readings (u ⬝ v 0) c) := by
  intro i hi
  have same : xs.map (sub (one (c i))) = xs := by
    exact List.map_congr_left (g:=id) (fun x hx => fixed (g.1 x hx).1 _) |>.trans (List.map_id _)
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,stackMap,same,fixed (delaySafe hu).1,fixed safeI.1,one]
  have e := (((g.2 i hi).app (.refl _)).trans (Rows.identity (delay u))).app (.refl ident)
  exact ((e.trans (force hu)).app (.refl _)).app (.refl _)

/-- The same open probe works before either input is chosen. -/
theorem oneOccurrence {m c x} (hc : Markers (m+1) c) (hx : Closed x) :
    ∃ s, OneFree s ∧ ∀ p q, Input (m+1) p → Input (m+1) q →
      (Solves (wrap (m+1) p) (wrap (m+1) q) x ↔
        Solves (normalized c p) (normalized c q) s) := by
  obtain ⟨xs,g⟩ := DeedProbe.common hc.closed hc.nf
  obtain ⟨d,hd,r⟩ := Observe.decoder hc
  obtain ⟨hu,test⟩ := Sharp.oneFree hc hx hd r
  refine ⟨openTest xs (Sharp.reader m (Sharp.test m d x)),shape g.1 hu,fun p q hp hq => ?_⟩
  exact (test p q hp hq).trans (((Rows.encoded hp hq (c:=c) (a:=readings (Sharp.reader m (Sharp.test m d x) ⬝ v 0) c)
    (s:=Sharp.reader m (Sharp.test m d x) ⬝ v 0) (fun _ _ => .refl _)).trans
      (Rows.encoded hp hq (openReads g hu)).symm).trans (codes hc hp hq _))

/-- A pair of possibly different prefixes. No compatibility is
required between the two lists for this part. -/
theorem both {m n c d} (hc : Markers m c) (hd : Markers n d) :
    ∃ xs, Resets m c xs ∧ Resets n d xs := by
  obtain ⟨k,h⟩ := Observe.finiteBound m (fun i => ht (c i))
  obtain ⟨l,j⟩ := Observe.finiteBound n (fun i => ht (d i))
  exact ⟨args (max k l),⟨fun _ => safeArgs,fun i hi =>
    reset (hc.closed i hi) (hc.nf i hi) (Nat.le_trans (h i hi) (Nat.le_max_left ..))⟩,
    fun _ => safeArgs,fun i hi =>
    reset (hd.closed i hi) (hd.nf i hi) (Nat.le_trans (j i hi) (Nat.le_max_right ..))⟩

theorem side {m c p s xs} (hc : Markers m c) (hp : Input m p)
    (g : Resets m c xs) (hs : Closed s) :
    normalized c p ⬝ wrapProbe xs s ≈β normalized c p ⬝ s := by
  have h := (normalize hp hc).1
  exact ((h.symm.app (.refl _)).trans (readBody hp.1 (readingsEq g hs))).trans
    (((readBody hp.1 (s:=s) (c:=c) (a:=readings s c)
      (fun _ _ => .refl _)).symm).trans (h.app (.refl _)))

/-- This works for any binary relation on the two answers, in
particular implication and equivalence. -/
theorem sameViews {m n c d p q u w} (hc : Markers m c) (hd : Markers n d)
    (a : Input m p) (b : Input n q) (e : Input m u) (f : Input n w)
    (R : Prop → Prop → Prop) :
    let bit := fun p q s => Solves (normalized c p) (normalized d q) s
    (∀ s, CleanDeed s → R (bit p q s) (bit u w s)) ↔
    (∀ s, Closed s → R (bit p q s) (bit u w s)) := by
  intro bit
  refine ⟨fun h s hs => ?_,fun h s hs => h s hs.1.1⟩
  obtain ⟨xs,g,j⟩ := both hc hd
  have eq {v z} (hv : Input m v) (hz : Input n z) :
      bit v z (wrapProbe xs s) = bit v z s :=
    propext (changeSides (side hc hv g hs) (side hd hz j hs))
  simpa only [eq a b,eq e f] using h _ (isDeed hs g.1)

/-- An exact single test in the stated syntax, independent of both inputs. -/
def ExactTest (D : T → Prop) (P : Nat → T → Prop) (m : Nat) (c : Env) :=
  ∀ x, Closed x → ∃ s, D s ∧ ∀ p q, P m p → P m q →
    (Solves (wrap m p) (wrap m q) x ↔ Solves (normalized c p) (normalized c q) s)

theorem cleanTest {m c} (hc : Markers (m+1) c) :
    ExactTest CleanDeed CleanBody (m+1) c := by
  intro x _
  obtain ⟨s,h,e⟩ := Probe.singleton hc x
  obtain ⟨xs,g⟩ := DeedProbe.common hc.closed hc.nf
  exact ⟨_,isDeed h g.1,fun p q hp hq =>
    ((DeedProbe.sameBit hc g h hp.1 hq.1).trans (e p q hp hq)).symm⟩

theorem unary {c} (hc : Markers 1 c) : ExactTest CleanDeed Input 1 c := by
  intro x hx
  obtain ⟨xs,g⟩ := DeedProbe.common hc.closed hc.nf
  have hs := Plotkin.bigger hx 1
  have e : lam x ⬝ c 0 ≈β x := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed hx]; exact .refl _
  refine ⟨wrapProbe xs (lam x),isDeed (s:=lam x) hs g.1,fun p q hp hq => ?_⟩
  have j : Rows.Enc 1 c p q (lam x) ↔ Solves (wrap 1 p) (wrap 1 q) x :=
    (FrontierResearch.unary ..).trans (changeSides ((Conv.refl _).app e) ((Conv.refl _).app e))
  exact j.symm.trans ((codes hc hp hq _).trans
    (DeedProbe.sameBit (s:=lam x) hc g hs hp hq).symm)

open Arities

/-- Count actual binders. Markers are in source order and are
reversed under the prefix to match the de Bruijn convention. -/
def Recovers (D : T → Prop) (P : Nat → T → Prop) (m n : Nat) (c : Env) :=
  ∀ p q u w, P m p → P n q → P m u → P n w →
    (∀ s, D s → (Arities.encoded (m-1) (n-1) c p q s ↔
                  Arities.encoded (m-1) (n-1) c u w s)) →
    ∀ x, Closed x → (Solves (wrap m p) (wrap n q) x ↔ Solves (wrap m u) (wrap n w) x)

theorem deedIff {m n c P} (hc : Markers (m+1) (slots m c))
    (hd : Markers (n+1) (slots n c)) (subtype : ∀ {k p}, P k p → Input k p) :
    Recovers CleanDeed P (m+1) (n+1) c ↔ Determines P m n c := by
  constructor
  · exact fun h p q u w a b e f j => h p q u w a b e f (fun s hs => j s hs.1.1)
  · intro h p q u w a b e f j
    exact h p q u w a b e f ((sameViews hc hd (subtype a) (subtype b)
      (subtype e) (subtype f) Iff).mp j)

/-- A converse against even unrestricted open observations. -/
theorem equalLengths {D P m n c}
    (subtype : ∀ {k p}, CleanInput k p → P k p)
    (h : Recovers D P (m+1) (n+1) c) : m = n := by
  have firstGood (i) := subtype (p:=firstBody i) ⟨firstInput _,firstEtaFree _⟩
  have otherGood (i) := subtype (p:=duplicateBody i) ⟨duplicateInput _,duplicateEtaFree _⟩
  have eq := h _ _ _ _ (firstGood m) (firstGood n) (otherGood m) (otherGood n)
    (fun s _ => iff_of_true (agreeEverywhere m n c s).1 (agreeEverywhere m n c s).2)
    selfLambda selfLambdaClosed
  rcases Nat.lt_trichotomy m n with lt | same | gt
  · exact (firstOriginalFails lt (eq.mpr (duplicateOriginalSolves m n))).elim
  · exact same
  · exact (firstOriginalFails gt (eq.mpr (duplicateOriginalSolves m n)).symm).elim

theorem boundary {m n c} (hm : 0 < m) (hn : 0 < n)
    (hc : Markers m (slots (m-1) c)) (hd : Markers n (slots (n-1) c)) :
    (Recovers CleanDeed Input m n c ↔ m = 1 ∧ n = 1) ∧
    (Recovers CleanDeed CleanBody m n c ↔ m = n) ∧
    (Recovers CleanDeed CleanInput m n c ↔ m = n) ∧
    (Recovers OneFree Input m n c ↔ m = n) := by
  cases m with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      change Markers (m+1) (slots m c) at hc
      change Markers (n+1) (slots n c) at hd
      refine ⟨(deedIff hc hd (fun h => h)).trans ((general hc).trans (by omega)),
        (deedIff hc hd (fun h => h.1)).trans ((cleanBodies hc).trans (by omega)),
        (deedIff hc hd (fun h => h.1)).trans ((cleanInputs hc).trans (by omega)),?_,?_⟩
      · exact fun h => congrArg Nat.succ (equalLengths (fun z => z.1) h)
      · intro h
        obtain rfl := Nat.succ.inj h
        intro p q u w a b e f j x hx
        obtain ⟨s,hs,ok⟩ := oneOccurrence hc hx
        exact (ok p q a b).trans ((j s hs).trans (ok u w e f).symm)

/-- At a marker chosen after the deed, every deed can be made to
return I. This includes the case of no body arguments. -/
theorem returnsI {d} (hd : Deed d) :
    ∃ c, Probe.Safe c ∧ d ⬝ c ≈β ident := by
  obtain ⟨cd,p,rfl,np⟩ := hd
  obtain ⟨i,xs,hi,_,e⟩ := DeedProbe.spine (m:=1) (p:=p) ⟨cd,np⟩
  obtain rfl : i = 0 := by omega
  refine ⟨_,safeConst xs.length,?_⟩
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [e,stackMap,sub,one]
  exact discard (n:=xs.length) (k:=0) _ (by simp) (by simp)

/-- Even the *bit* of the unary equation a = a I cannot be
matched across all singleton marker lists at once. -/
def unaryBit (c s : T) := Rows.Enc 1 (fun _ => c) (v 0) (v 0 ⬝ ident) s

theorem bitIff (c s) : unaryBit c s ↔ s ⬝ c ≈β s ⬝ c ⬝ ident := by
  have r : Reads 1 (fun _ => c) s (fun _ => s ⬝ c) := fun _ _ => .refl _
  exact Rows.encoded (by simp [Input,Neutral,Head]) (by simp [Input,Neutral,Head,ident]) r

theorem varyingMarkers {d} (hd : Deed d) :
    ∃ c, Probe.Safe c ∧ unaryBit c d ∧ ¬ unaryBit c (lam loop) := by
  obtain ⟨c,hc,e⟩ := returnsI hd
  refine ⟨c,hc,(bitIff ..).mpr (e.trans ((e.app (.refl ident)).trans
    (Rows.identity ident)).symm),fun bad => ?_⟩
  have h : lam loop ⬝ c ≈β loop := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed (show Closed loop by simp [Closed,loop,delta])]
    exact .refl _
  have k : loop ≈β tag 0 :=
    (changeSides h (h.app (.refl ident))).mp ((bitIff ..).mp bad)
  obtain ⟨_,_,_,l,r⟩ := k
  have same {p q n} (a : ∀ {t}, Par p t → t = p) (j : Run n p q) : q = p := by
    induction n with
    | zero => cases j; rfl
    | succ n ih =>
      cases j with
      | step u w => rw [a u] at w; exact ih w
  have impossible : loop = tag 0 := (same loopStill l).symm.trans (same tagStill r)
  contradiction

end FrontierResearch.Information
