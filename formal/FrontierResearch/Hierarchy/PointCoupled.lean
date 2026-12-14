import FrontierResearch.Hierarchy.PointMerge
import FrontierResearch.Hierarchy.PointKernel
import FrontierResearch.Hierarchy.PointArity

/-! The shared datum in a conditional comparison. The candidate below
satisfies the full open law and has no single exact closed probe.
This does not by itself decide recovery from the entire set. -/
namespace FrontierResearch.Hierarchy.Coupled
open T Rows Plotkin Trace Candidate Merge
local infixl:72 " ⬝ " => T.ap

def stage (k p z t) := loop ⬝ k ⬝ p ⬝ whenEqual z p p (eta p) t
def body (k p t) := stage k p (k ⬝ ident) t
def subject := wrap 3 (body (v 2) (v 1) (v 0))
def query (a k p t : T) := a ⬝ k ⬝ p ⬝ t

theorem subStage (σ k p z t) : sub σ (stage k p z t) =
    stage (sub σ k) (sub σ p) (sub σ z) (sub σ t) := by
  simp only [stage,sub,subWhenEqual,subEta,fixed (show Closed loop from (tagClosed 0).1)]

theorem subBody (σ k p t) : sub σ (body k p t) = body (sub σ k) (sub σ p) (sub σ t) := by
  simp only [body,subStage,sub,fixed DeedProbe.safeI.1]

theorem closed : Closed subject := by
  have h := Commands.substituted (n:=3) (σ:=fun i => if i < 3 then v i else ident)
    (by intro i; split; exact ‹_›; exact bigger DeedProbe.safeI.1 _)
    (body (v 2) (v 1) (v 0))
  rw [subBody] at h
  exact h

theorem compute (k p t) : query subject k p t ≈β body k p t := by
  have e := full 3 (body (v 2) (v 1) (v 0)) (push t (push p (one k)))
  rw [subBody] at e
  exact e

theorem stageParams {k p z t l q w u}
    (e : stage k p z t ≈β stage l q w u) : k ≈β l ∧ p ≈β q ∧ z ≈β w := by
  have h := cancel (rigidApp (rigidApp rigidLoop _) _) (rigidApp (rigidApp rigidLoop _) _) e
  have j := cancel (rigidApp rigidLoop _) (rigidApp rigidLoop _) h.1
  exact ⟨(cancel rigidLoop rigidLoop j.1).2,j.2,parameter h.2⟩

theorem answers (k p t u) :
    query subject k p t ≈β query subject k p u ↔
      t ≈β u ∨ (k ⬝ ident ≈β p ∧ Across p (eta p) t u) := by
  rw [changeSides (compute ..) (compute ..),← condition]
  have r := rigidApp (rigidApp rigidLoop k) p
  exact ⟨fun e => (cancel r r e).2,fun h => (Conv.refl _).app h⟩

theorem keyTest (k p) :
    query subject k p p ≈β query subject k p (eta p) ↔
      p ≈β eta p ∨ k ⬝ ident ≈β p := by
  rw [answers]
  exact ⟨fun h => h.imp_right And.left,fun h =>
    h.imp_right (fun e => ⟨e,.inl ⟨.refl _,.refl _⟩⟩)⟩

theorem law (k) : query subject k (k ⬝ ident) (k ⬝ ident) ≈β
    query subject k (k ⬝ ident) (eta (k ⬝ ident)) :=
  (keyTest ..).mpr (.inr (.refl _))

theorem miss {k p} (r : Rigid p) (bad : ¬ k ⬝ ident ≈β p) :
    ¬ query subject k p p ≈β query subject k p (eta p) := by
  intro e
  exact r _ (((keyTest ..).mp e).resolve_right bad)

def lawSide (a : T) (t : T) := lam (query (wk a) (v 0) (v 0 ⬝ ident) t)
def pre (a) := lawSide a (v 0 ⬝ ident)
def post (a) := lawSide a (eta (v 0 ⬝ ident))

theorem subPre (σ a) : sub σ (pre a) = pre (sub σ a) := by
  simp only [pre,lawSide,query,sub,throughWk]
  rfl

theorem subPost (σ a) : sub σ (post a) = post (sub σ a) := by
  simp only [post,lawSide,query,sub,throughWk,subEta]
  rfl

theorem obeys : pre subject ≈β post subject := by
  unfold pre post lawSide
  rw [show wk subject = subject from fixedRen closed _]
  exact (law _).abs

theorem useLaw {a k b} (h : pre a ≈β post a) (e : k ⬝ ident ≈β b) :
    query a k b b ≈β query a k b (eta b) := by
  have d := ((wrap_iff 1 _ _).mp h).inst (one k)
  simp only [sub,subEta,dropWk,one,fixed DeedProbe.safeI.1] at d
  exact (changeSides (((Conv.refl _).app e).app e)
    (((Conv.refl _).app e).app (etaCongr e))).mp d

theorem neverVar {t} (c : Closed t) (i) : ¬ t ≈β v i := by
  intro h
  have j := h.inst (fun _ => ident)
  rw [fixed c,sub] at j
  exact rigidVar i _ (h.symm.trans j)

/-- The separating input is allowed to depend on the proposed test.
For a rigid last reading use the abstract guard to force the equality
at the delayed literal of that reading. -/
theorem noOneTwo {c} (hc : Markers 2 c) : ¬ Arity.One 2 c subject := by
  rintro ⟨z,cz,h⟩
  let a := z ⬝ c 1
  let b := z ⬝ c 0
  have cb : Closed b := ⟨cz,hc.closed _ (by decide)⟩
  let k := DeedProbe.delay b
  have ck : Closed k := (DeedProbe.delaySafe cb).1
  have nk : Normal k := (DeedProbe.delaySafe cb).2.1
  have eq {p q} (i : Input 2 p) (j : Input 2 q) :
      sub (row 1 subject) p ≈β sub (row 1 subject) q ↔
      sub (fun i => z ⬝ c i) p ≈β sub (fun i => z ⬝ c i) q :=
    Probe.originalRow.symm.trans ((h _ _ i j).trans (Universal.deedRow i j hc))
  have y : query a k b b ≈β query a k b (eta b) := by
    by_cases t : ∃ u, b ≈β lam u
    · obtain ⟨u,e⟩ := t
      exact (Conv.refl _).app (e.trans ((etaLam u).symm.trans (etaCongr e.symm)))
    · have r : Rigid b := fun u e => t ⟨u,e⟩
      have f : Input 2 (v 0 ⬝ pre (v 1)) := by
        simp [Input,Neutral,Head,pre,lawSide,query,wk,ident]
      have g : Input 2 (v 0 ⬝ post (v 1)) := by
        simp [Input,Neutral,Head,post,lawSide,query,wk,eta,ident,up]
      have u := eq f g
      simp only [sub,subPre,subPost,first closed] at u
      have e := u.mp ((Conv.refl _).app obeys)
      exact useLaw (cancel r r e).2 (DeedProbe.force cb)
  have l := bigger ck 2
  have d : Input 2 (query (v 1) k (v 0) (v 0)) := by
    simp [Input,Neutral,Head,query,l,nk]
  have f : Input 2 (query (v 1) k (v 0) (eta (v 0))) := by
    simp [Input,Neutral,Head,query,l,nk,eta,wk]
  have e := eq d f
  simp only [query,sub,subEta,fixed ck,first closed,tail (Nat.lt_succ_self 0)] at e
  exact miss (k:=k) (rigidVar 0) (fun j => neverVar cb 0 ((DeedProbe.force cb).symm.trans j))
    (e.mpr y)

theorem noOne {m c} (hc : Markers (m+2) c) : ¬ Arity.One (m+2) c subject :=
  fun e => noOneTwo (selectors 2) ((Arity.oneArities hc (selectors 2) closed).mp e)

/-- An open computation supplied as normal syntax. -/
def delay (u) := lam (Rows.freeze 0 (wk u))

theorem delayed {n u} (h : Scope n u) : Scope n (delay u) ∧ Normal (delay u) :=
  Rows.frozen (k:=n+1) (d:=0) (scopeRen h (fun _ j => Nat.succ_lt_succ j))
    (Nat.zero_lt_succ _)

theorem force (u) : delay u ⬝ ident ≈β u := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  have h := Rows.thaw (d:=0) (s:=one ident) (.refl _) (wk u)
  rwa [dropWk] at h

theorem forceSub (σ u) : sub σ (delay u) ⬝ ident ≈β sub σ u := by
  have h := (force u).inst σ
  rw [sub,fixed DeedProbe.safeI.1] at h
  exact h

theorem stageCongr (k p t) {z w} (e : z ≈β w) : stage k p z t ≈β stage k p w t := by
  obtain ⟨n,h⟩ := Diagram.finiteScope (stage (wk k) (wk p) (v 0) (wk t))
  have d := subCongr (s:=one z) (r:=one w) h (fun i _ => by
    cases i with
    | zero => exact e
    | succ => exact .refl _)
  simp only [subStage,dropWk,sub,one] at d
  exact d

/-- A term agreeing with the observable P at every closed tail,
obtained by changing only one computed reference. -/
def output (k a) := query a k ident ident
def perturbed (k h b) := stage k ident (h ⬝ b) ident

theorem perturb {h} (ch : Closed h) (flat : ∀ b, Closed b → h ⬝ b ≈β h ⬝ ident)
    (bad : ¬ h ⬝ v 0 ≈β h ⬝ ident) :
    ∃ k, Closed k ∧ Normal k ∧
      (∀ b, Closed b → perturbed k h b ≈β output k subject) ∧
      ¬ perturbed k h (v 0) ≈β output k subject := by
  let k := DeedProbe.delay (h ⬝ ident)
  have ct : Closed (h ⬝ ident) := ⟨ch,DeedProbe.safeI.1⟩
  have d := DeedProbe.force ct
  refine ⟨k,(DeedProbe.delaySafe ct).1,(DeedProbe.delaySafe ct).2.1,?_,?_⟩
  · intro b cb
    exact (stageCongr _ _ _ ((flat b cb).trans d.symm)).trans (compute ..).symm
  · intro e
    exact bad ((stageParams (e.trans (compute ..))).2.2.trans d)

theorem existsPerturbation :
    ∃ k u, Closed k ∧ Normal k ∧ Scope 1 u ∧
      (∀ σ : Env, Closed (σ 0) → sub σ u ≈β output k subject) ∧
      (∀ σ : Env, σ 0 = v 0 → ¬ sub σ u ≈β output k subject) := by
  obtain ⟨s,d⟩ := Quotient.fullReader
  let h := Quotient.reader s
  have ch := Quotient.readerClosed s
  have flat (b) (cb : Closed b) : h ⬝ b ≈β h ⬝ ident :=
    (changeSides (Quotient.read ..) (Quotient.read ..)).mpr
      ((Conv.refl _).app ((d ..).mpr (.inr
        ⟨Quotient.memberClosed _ cb,Quotient.memberClosed _ DeedProbe.safeI.1⟩)))
  have bad : ¬ h ⬝ v 0 ≈β h ⬝ ident := by
    intro e
    have g := (changeSides (Quotient.read ..) (Quotient.read ..)).mp e
    have r := rigidApp rigidLoop (tower 0)
    rcases (d ..).mp (cancel r r g).2 with j|⟨j,_⟩
    · exact rigidVar 0 _ j
    · obtain ⟨t,c,q⟩ := Quotient.hasClosed j
      exact neverVar c 0 q.symm
  obtain ⟨k,ck,nk,g,no⟩ := perturb ch flat bad
  have inst (σ) : sub σ (perturbed k h (v 0)) = perturbed k h (σ 0) := by
    simp only [perturbed,subStage,sub,fixed ck,fixed ch,h,fixed DeedProbe.safeI.1]
  refine ⟨k,perturbed k h (v 0),ck,nk,?_,?_,?_⟩
  · have w := Commands.substituted (n:=1) (σ:=fun _ => v 0)
      (by intro; exact Nat.zero_lt_succ _) (perturbed k h (v 0))
    rw [inst] at w
    exact w
  · intro σ c
    rw [inst]
    exact g _ c
  · intro σ e
    rw [inst,e]
    exact no

theorem rigidOutput (k) : Rigid (output k subject) := by
  intro t e
  exact rigidApp (rigidApp (rigidApp rigidLoop _) _) _ _ ((compute ..).symm.trans e)

/-- No readout from the family retaining the first argument,
even though that family varies over every possible closed tail. -/
theorem noFixed {c} (hc : Markers 2 c) :
    ¬ Point (fun z => Closed z ∧ z ⬝ c 1 ≈β subject) 2 c subject := by
  obtain ⟨k,u,ck,nk,sc,agree,bad⟩ := existsPerturbation
  let p := output k (v 1)
  have a : Input 2 p := by simp [p,output,query,Input,Neutral,Head,ident,bigger ck 2,nk]
  obtain ⟨j,b⟩ := delayed (Diagram.widen sc (show 1 ≤ 2 by decide))
  have t : Input 2 (query (v 1) (delay u) p p) :=
    ⟨⟨⟨⟨by simp,j⟩,a.1⟩,a.1⟩,by simp [query,Head],by simp [Head],
      ⟨by simp [Head],⟨by simp [Head],trivial,b⟩,a.2.2⟩,a.2.2⟩
  have v : Input 2 (query (T.v 1) (delay u) p (eta p)) :=
    ⟨⟨t.1.1,scopeRen a.1 (fun _ i => Nat.succ_lt_succ i),Nat.zero_lt_succ _⟩,
      by simp [query,Head],t.2.2.1,t.2.2.2.1,
      renHead a.2.1 _,renNormal a.2.2 _,trivial⟩
  let R := row 1 subject
  have init : R 1 = subject := first closed 1
  have ref : sub R p = output k subject := by
    simp only [p,output,query,sub,fixed ck,init,fixed DeedProbe.safeI.1]
  intro point
  have eq := point _ _ _ _ t t t v (fun z h => by
    apply iff_of_true (.refl _)
    apply (Universal.deedRow t v hc).mpr
    let σ (i) := z ⬝ c i
    have ueq := (forceSub σ u).trans (agree σ ⟨h.1,hc.closed _ (by decide)⟩)
    have peq : sub σ p ≈β output k subject := by
      simp only [p,output,query,sub,fixed ck,fixed DeedProbe.safeI.1]
      exact ((h.2.app (.refl _)).app (.refl _)).app (.refl _)
    simp only [query,sub,subEta]
    apply (changeSides ((((h.2.app (.refl _)).app peq).app peq))
      (((h.2.app (.refl _)).app peq).app (etaCongr peq))).mpr
    exact (keyTest ..).mpr (.inr ueq))
  have e := Probe.originalRow.mp (eq.mp (.refl _))
  change sub R _ ≈β sub R _ at e
  simp only [query,sub,init,subEta,ref] at e
  exact miss (k:=sub R (delay u)) (rigidOutput k)
    (fun q => bad R rfl ((forceSub R u).symm.trans q)) e

end FrontierResearch.Hierarchy.Coupled
