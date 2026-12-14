import FrontierResearch.Hierarchy.PointCoupled
import FrontierResearch.Divergence

/-! The equations used in the coupled obstruction. A guard that forces
agreement on all delays with equal results suffices. -/

namespace FrontierResearch.Hierarchy.Coupled
open T Rows Plotkin Trace Candidate
local infixl:72 " ⬝ " => T.ap

def Data (n : Nat) (p : T) := Scope n p ∧ Normal p

theorem compiledSub {σ : Env} {d : T} (h : Neutral (sub σ d))
    (n : ∀ i, Normal (σ i)) (p) : Normal (sub σ (Universal.compile d p)) := by
  induction p generalizing d σ with
  | v i => exact n i
  | lam _ ih =>
    apply ih (σ:=ext σ) (d:=wk d)
    · rw [throughWk]
      exact ⟨renHead h.1 _,renNormal h.2 _⟩
    · intro i
      cases i with
      | zero => trivial
      | succ i => exact renNormal (n i) _
  | ap _ _ l r =>
    exact ⟨by simp [Head],⟨h.1,h.2,l h n⟩,h.1,h.2,r h n⟩

theorem delaySub {σ : Env} (n : ∀ i, Normal (σ i)) (p) : Normal (sub σ (delay p)) := by
  apply compiledSub (d:=v 0) (σ:=ext σ) (p:=wk p)
  · simp [ext,Neutral,Head]
  · intro i
    cases i with
    | zero => trivial
    | succ i => exact renNormal (n i) _

def raw (h) := stage (v 1) ident (h ⬝ v 0) ident
def secondThunk (k h t) := sub (push t (one k)) (delay (raw h))

theorem rawScope {h} (ch : Closed h) : Scope 2 (raw h) := by
  let σ : Env := fun i => if i < 2 then v i else ident
  have e := Commands.substituted (n:=2) (σ:=σ)
    (by intro i; unfold σ; split; exact ‹_›; exact bigger DeedProbe.safeI.1 _) (raw h)
  rw [raw,subStage,sub,sub,fixed ch] at e
  exact e

theorem thunkNormal {k h t} (ck : Data 2 k) (ch : Closed h) (ct : Data 2 t) :
    Data 2 (secondThunk k h t) := by
  refine ⟨scopeSub (delayed (rawScope ch)).1 ?_,delaySub ?_ _⟩
  · intro i hi
    cases i with
    | zero => exact ct.1
    | succ i => cases i with
      | zero => exact ck.1
      | succ => omega
  · intro i
    cases i with
    | zero => exact ct.2
    | succ i => cases i with
      | zero => exact ck.2
      | succ => trivial

theorem secondSub {h} (ch : Closed h) (σ k t) :
    sub σ (secondThunk k h t) = secondThunk (sub σ k) h (sub σ t) := by
  rw [secondThunk,subSub,secondThunk]
  apply agree (delayed (rawScope ch)).1
  intro i hi
  cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => rfl
    | succ => omega

theorem secondCongr {h} (ch : Closed h) (k) {t u} (e : t ≈β u) :
    secondThunk k h t ≈β secondThunk k h u := by
  apply subCongr (delayed (rawScope ch)).1
  intro i hi
  cases i with
  | zero => exact e
  | succ => exact .refl _

theorem secondEval {h} (ch : Closed h) (k t) :
    secondThunk k h t ⬝ ident ≈β perturbed k h t := by
  have e := forceSub (push t (one k)) (raw h)
  simp only [raw,subStage,sub,fixed ch,fixed DeedProbe.safeI.1] at e
  exact e

def store (h b) := portH h (eta b)
def datum (a h b) := output (store h b) a
def variant (h b t) := secondThunk (store h b) h t
def Accept (a k p) := query a k p p ≈β query a k p (eta p)

def ByValue (a) :=
  ∀ k l p, Closed k → Closed l → Closed p → eta k ≈β k → eta l ≈β l →
    k ⬝ ident ≈β l ⬝ ident → (Accept a k p ↔ Accept a l p)

theorem byValue : ByValue subject := by
  intro k l p _ _ _ _ _ e
  simp only [Accept,keyTest,changeSides e (Conv.refl p)]

theorem originalTest {h} (ch : Closed h) (t) :
    Accept subject (variant h (v 0) t) (datum subject h (v 0)) ↔
      h ⬝ t ≈β h ⬝ eta (v 0) := by
  let k := store h (v 0)
  have e : k ⬝ ident ≈β h ⬝ eta (v 0) := readPort ch _
  rw [Accept,keyTest]
  constructor
  · rintro (a|b)
    · exact (rigidOutput _ _ a).elim
    · have l := (secondEval ch k t).symm.trans (b.trans (compute ..))
      exact (stageParams l).2.2.trans e
  · intro f
    exact .inr ((secondEval ch k t).trans
      ((stageCongr _ _ _ (f.trans e.symm)).trans (compute ..).symm))

def atName (a g) := sub (fun _ => a) g
def Holds (g j a) := atName a g ≈β atName a j
def L (g a h b t) := b ⬝ atName a g ⬝ query a (variant h b t) (datum a h b) (datum a h b)
def R (j a h b t) := b ⬝ atName a j ⬝ query a (variant h b t) (datum a h b) (eta (datum a h b))

theorem strip {b} (r : Rigid b) (g j a h t) :
    L g a h b t ≈β R j a h b t ↔ Holds g j a ∧ Accept a (variant h b t) (datum a h b) := by
  constructor
  · intro e
    have l := cancel (rigidApp r _) (rigidApp r _) e
    exact ⟨(cancel r r l.1).2,l.2⟩
  · rintro ⟨f,k⟩
    exact ((Conv.refl _).app f).app k

theorem atSub (σ a g) : sub σ (atName a g) = atName (sub σ a) g := subSub ..

theorem instantiate {h} (ch : Closed h) (g j σ a b t) :
    sub σ (L g a h b t) = L g (sub σ a) h (sub σ b) (sub σ t) ∧
    sub σ (R j a h b t) = R j (sub σ a) h (sub σ b) (sub σ t) := by
  simp only [L,R,query,variant,datum,output,store,sub,atSub,secondSub ch,subEta,
    instantiatePort ch,fixed DeedProbe.safeI.1]
  exact ⟨trivial,trivial⟩

theorem sides {h g j t} (ch : Closed h) (fg : Data 1 g) (fj : Data 1 j) (d : Data 2 t) :
    Input 2 (L g (v 1) h (v 0) t) ∧ Input 2 (R j (v 1) h (v 0) t) := by
  have scopeName {z} (e : Data 1 z) : Data 2 (atName (v 1) z) :=
    ⟨scopeSub e.1 (fun _ _ => by simp),subNormal e.2 e.1 (fun _ _ => by simp [Neutral,Head])⟩
  have k : Data 2 (store h (v 0)) := by
    have c := bigger (DeedProbe.delaySafe ch).1 3
    have n := (DeedProbe.delaySafe ch).2.1
    simp [Data,store,portH,eta,wk,up,Head,c,n]
  have u : Input 2 (datum (v 1) h (v 0)) := by
    simp [Input,Neutral,Head,datum,output,query,k.1,k.2,ident]
  have e : Data 2 (eta (datum (v 1) h (v 0))) :=
    ⟨⟨scopeRen u.1 (fun _ i => Nat.succ_lt_succ i),Nat.zero_lt_succ _⟩,
      renHead u.2.1 _,renNormal u.2.2 _,trivial⟩
  have w : Data 2 (variant h (v 0) t) := thunkNormal k ch d
  simp [L,R,Input,Neutral,Head,query,(scopeName fg).1,(scopeName fg).2,
    (scopeName fj).1,(scopeName fj).2,u.1,u.2.2,w.1,w.2,e.1,e.2]

theorem closedArgs {a b h} (ca : Closed a) (cb : Closed b) (ch : Closed h) :
    Closed (datum a h b) ∧ Closed (variant h b b) ∧ Closed (variant h b (eta b)) := by
  have ce : Closed (eta b) := ⟨scopeRen cb (by intros; omega),Nat.zero_lt_succ _⟩
  have ck : Closed (store h b) :=
    ⟨⟨⟨Nat.zero_lt_succ _,bigger (DeedProbe.delaySafe ch).1 1⟩,Nat.zero_lt_succ _⟩,
      scopeRen ce (by intros; omega)⟩
  have help {t} (c : Closed t) : Closed (variant h b t) := by
    apply scopeSub (delayed (rawScope ch)).1
    intro i j
    cases i with
    | zero => exact c
    | succ i => cases i with
      | zero => exact ck
      | succ => omega
  exact ⟨⟨⟨⟨ca,ck⟩,DeedProbe.safeI.1⟩,DeedProbe.safeI.1⟩,help cb,help ce⟩

theorem sameWhen {a b h g j} (ca : Closed a) (cb : Closed b) (ch : Closed h)
    (e : h ⬝ b ≈β h ⬝ eta b)
    (rule : Rigid b → Holds g j a → ByValue a) :
    L g a h b b ≈β R j a h b b ↔ L g a h b (eta b) ≈β R j a h b (eta b) := by
  by_cases l : ∃ z, b ≈β lam z
  · obtain ⟨z,u⟩ := l
    have f := u.trans ((etaLam z).symm.trans (etaCongr u.symm))
    have d := secondCongr ch (store h b) f
    have q := ((Conv.refl a).app d).app (Conv.refl (datum a h b))
    exact changeSides ((Conv.refl _).app (q.app (.refl _))) ((Conv.refl _).app (q.app (.refl _)))
  have r : Rigid b := fun z u => l ⟨z,u⟩
  rw [strip r,strip r]
  by_cases c : Holds g j a
  · rw [and_iff_right c,and_iff_right c]
    obtain ⟨p,k,t⟩ := closedArgs ca cb ch
    apply rule r c _ _ _ k t p (etaLam _) (etaLam _)
    exact (secondEval ch _ _).trans
      ((stageCongr _ _ _ e).trans (secondEval ch _ _).symm)
  · simp [c]

/-- It suffices to force dependence on the result at I for closed delays. -/
theorem exclude {c g j D} (hc : Markers 2 c) (fg : Data 1 g) (fj : Data 1 j)
    (yes : Holds g j subject) (cd : ∀ z, D z → Closed z)
    (rule : ∀ z, D z → Rigid (z ⬝ c 0) → Holds g j (z ⬝ c 1) → ByValue (z ⬝ c 1)) :
    ¬ Point D 2 c subject := by
  obtain ⟨_,_,_,hs,hn,hb,all⟩ := Programs.enumeration
  obtain ⟨h,ch,ok,bad⟩ := Plotkin.witness hs hn hb all
  obtain ⟨i,k⟩ := sides ch fg fj (t:=v 0) ⟨by simp,trivial⟩
  obtain ⟨u,w⟩ := sides ch fg fj (t:=eta (v 0)) (by simp [Data,eta,wk,Head])
  intro point
  have e := point _ _ _ _ i k u w (by
    intro z hz
    rw [Universal.deedRow i k hc,Universal.deedRow u w hc]
    simp only [(instantiate ch g j ..).1,(instantiate ch g j ..).2,sub,subEta]
    have cl (i) (j : i < 2) : Closed (z ⬝ c i) := ⟨cd z hz,hc.closed i j⟩
    exact sameWhen (cl 1 (by decide)) (cl 0 (by decide)) ch (ok _ (cl 0 (by decide)))
      (rule z hz))
  simp only [Probe.originalRow,(instantiate ch g j ..).1,(instantiate ch g j ..).2,
    subEta,sub,first closed,tail (Nat.lt_succ_self 0)] at e
  rw [strip (rigidVar 0),strip (rigidVar 0),originalTest ch,originalTest ch] at e
  exact bad (e.mpr ⟨yes,.refl _⟩).2

end FrontierResearch.Hierarchy.Coupled
