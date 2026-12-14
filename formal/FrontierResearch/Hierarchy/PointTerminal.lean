import FrontierResearch.Hierarchy.PointExposure

/-! A coupled comparison of k I with p. At a recoverable candidate,
the universal law forces acceptance at every abstraction. -/
namespace FrontierResearch.Hierarchy.Terminal
open T Rows Plotkin Trace Candidate Coupled Interpolate Exposure
local infixl:72 " ⬝ " => T.ap

variable {a b f p t u g j h x : T}

def useTwo (f b t) := sub (push b (one t)) f

theorem twoSub (s : Scope 2 f) (σ b t) :
    sub σ (useTwo f b t) = useTwo f (sub σ b) (sub σ t) := by
  rw [useTwo,subSub,useTwo]
  apply agree s
  intro i hi
  cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => rfl
    | succ => omega

theorem twoCongr (s : Scope 2 f) {b c t u} (l : b ≈β c) (r : t ≈β u) :
    useTwo f b t ≈β useTwo f c u := by
  apply subCongr s
  intro i hi
  cases i with
  | zero => exact l
  | succ i => cases i with
    | zero => exact r
    | succ => omega

theorem twoScope {n} (s : Scope 2 f) (l : Scope n b) (r : Scope n t) : Scope n (useTwo f b t) := by
  apply scopeSub s
  intro i hi
  cases i with
  | zero => exact l
  | succ i => cases i with
    | zero => exact r
    | succ => omega

theorem rowTwo (s : Scope 2 p) (cx : Closed x) :
    sub (row 1 x) p = useTwo p (v 0) x := by
  apply agree s
  intro i hi
  cases i with
  | zero => exact tail (Nat.lt_succ_self 0) _
  | succ i => cases i with
    | zero => exact first cx _
    | succ => omega

theorem atZero (s : Scope 2 f) (t) : sub (put 1 t) f = useTwo f (v 0) t := by
  apply agree s
  intro i hi
  cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => rfl
    | succ => omega

def Alter (x p f) :=
  Data 2 p ∧ Scope 2 f ∧
  useTwo f (v 0) (eta (v 0)) ≈β useTwo p (v 0) x ∧
  ¬ useTwo f (v 0) (v 0) ≈β useTwo p (v 0) x ∧
  ∀ b, Closed b → useTwo f b b ≈β useTwo f b (eta b)

theorem alterWith (cx : Closed x) (see : ∀ {t u}, Scope 1 t → ¬ t ≈β u → Visible x t u) :
    ∃ p f, Alter x p f := by
  obtain ⟨_,_,_,hs,hn,hb,all⟩ := Programs.enumeration
  obtain ⟨h,ch,ok,bad⟩ := Plotkin.witness hs hn hb all
  have ct : Scope 1 (h ⬝ eta (v 0)) := by simp [bigger ch 1,eta,wk]
  obtain ⟨p,f,np,s,y,n⟩ := see ct (fun e => bad e.symm)
  let r := useTwo f (v 0) (h ⬝ v 1)
  have change (b t) : useTwo r b t = useTwo f b (h ⬝ t) := by
    change sub (push b (one t)) r = _
    unfold r
    rw [twoSub s,sub,sub,fixed ch]
    rfl
  simp only [atZero s,rowTwo np.1 cx] at y n
  refine ⟨p,r,np,twoScope s (by simp) ⟨bigger ch 2,by simp⟩,?_,?_,?_⟩
  · rwa [change]
  · rwa [change]
  · intro b cb
    rw [change,change]
    exact twoCongr s (.refl _) (ok _ cb)

theorem alteration (cx : Closed x) (law : OnAbstractions x) (non : ¬ Broad x) :
    ∃ p f, Alter x p f := alterWith cx (fun s n => expose cx law non s n)

def box (f b t) := useTwo (Coupled.delay f) b t

theorem boxData (s : Scope 2 f) (d : Data 2 t) : Data 2 (box f (v 0) t) := by
  refine ⟨twoScope (delayed s).1 (by simp) d.1,delaySub ?_ _⟩
  intro i
  cases i with
  | zero => trivial
  | succ i => cases i with
    | zero => exact d.2
    | succ => trivial

theorem boxForce (f b t) : box f b t ⬝ ident ≈β useTwo f b t :=
  forceSub (push b (one t)) f

def lastArg (e : Bool) (p : T) := if e then eta p else p
def check (e : Bool) (a k p) :=
  lam (query (wk a) (funPart k) (argPart p) (lastArg e (argPart p)))

theorem checkAt (ca : Closed a) (k p) :
    check false a k p ≈β check true a k p ↔ Accept a (funPart k) (argPart p) := by
  unfold check
  rw [show wk a = a from fixedRen ca _]
  exact wrap_iff 1 _ _

theorem checkData (e) (kh : Data 2 h) (pd : Data 2 p) : Data 2 (check e (v 1) h p) := by
  have k := funData kh
  have j := argData pd
  have u : Data 3 (eta (argPart p)) :=
    ⟨⟨scopeRen j.1 (fun _ i => Nat.succ_lt_succ i),Nat.zero_lt_succ _⟩,
      renHead j.2.1 _,renNormal j.2.2 _,trivial⟩
  have w : Data 3 (lastArg e (argPart p)) := by
    cases e
    · exact ⟨j.1,j.2.2⟩
    · exact u
  simp [check,query,Data,Head,k.1,k.2,j.1,j.2.2,w.1,w.2,wk]

theorem subCheck (e σ a k p) :
    sub σ (check e a k p) = check e (sub σ a) (sub σ k) (sub σ p) := by
  cases e <;> simp [check,query,lastArg,subArg,subFun,subEta,throughWk]

theorem checkCongr (e a p) (r : t ≈β u) : check e a t p ≈β check e a u p := by
  have j : funPart t ≈β funPart u := by
    apply Conv.abs
    apply (Conv.refl _).app
    exact ((Conv.refl _).app (r.map (wk ∘ wk) (fun g => (g.rename _).rename _))).app (.refl _)
  exact ((((Conv.refl _).app j).app (.refl _)).app (.refl _)).abs

def side (e : Bool) (g a f b t p) := b ⬝ atName a g ⬝ check e a (box f b t) p
def term (e : Bool) (g f t p) := side e g (v 1) f (v 0) t p

theorem valid (e) (fg : Data 1 g) (fs : Scope 2 f) (d : Data 2 t) (np : Data 2 p) :
    Input 2 (term e g f t p) := by
  have a : Data 2 (atName (v 1) g) :=
    ⟨scopeSub fg.1 (fun _ _ => by simp),subNormal fg.2 fg.1 (fun _ _ => by simp [Neutral,Head])⟩
  have c := checkData e (boxData fs d) np
  simp [term,side,Input,Neutral,Head,a.1,a.2,c.1,c.2]

theorem read (fs : Scope 2 f) (np : Data 2 p) (e g t σ) :
    sub σ (term e g f t p) =
      side e g (σ 1) f (σ 0) (sub σ t) (useTwo p (σ 0) (σ 1)) := by
  have y : sub σ p = useTwo p (σ 0) (σ 1) := by
    apply agree np.1
    intro i hi
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ => omega
  simp only [term,side,box,sub,atSub,subCheck,twoSub (delayed fs).1,y]

theorem strip (ca : Closed a) (r : Rigid b) (g j f t p) :
    side false g a f b t p ≈β side true j a f b t p ↔
    Holds g j a ∧ Accept a (funPart (box f b t)) (argPart p) := by
  rw [← checkAt ca]
  constructor
  · intro e
    have l := cancel (rigidApp r _) (rigidApp r _) e
    exact ⟨(cancel r r l.1).2,l.2⟩
  · rintro ⟨x,y⟩
    exact ((Conv.refl _).app x).app y

theorem closedHit (cx : Closed x) (law : OnAbstractions x) (alt : Alter x p f)
    (cb : Closed b) (choice : a ≈β x ∨ Broad a) (q : t = b ∨ t = eta b) :
    Accept a (funPart (box f b t)) (argPart (useTwo p b a)) := by
  rcases choice with e|e
  · rw [sameFirst e]
    obtain ⟨np,s,y,_,ok⟩ := alt
    have d := y.inst (one b)
    simp only [twoSub s,twoSub np.1,subEta,sub,one,fixed cx] at d
    have c : useTwo f b t ≈β useTwo f b (eta b) := by
      rcases q with rfl|rfl
      · exact ok _ cb
      · exact .refl _
    have eq := (boxForce f b t).trans
      (c.trans (d.trans (twoCongr np.1 (.refl b) e.symm)))
    apply law _ _ (etaLam _)
    exact (funEval _).trans ((Conv.refl _).app (eq.map wk (fun g => g.rename _)))
  · let k := funPart (box f b t)
    have y : eta k ≈β k := etaLam _
    have d := ((Conv.refl a).app y).app (Conv.refl (argPart (useTwo p b a)))
    exact (changeSides (d.app (.refl _)) (d.app (.refl _))).mp (e _ _)

theorem agreeClosed (cx : Closed x) (law : OnAbstractions x) (alt : Alter x p f)
    (ca : Closed a) (cb : Closed b) (pin : Holds g j a → a ≈β x ∨ Broad a) :
    side false g a f b b (useTwo p b a) ≈β side true j a f b b (useTwo p b a) ↔
    side false g a f b (eta b) (useTwo p b a) ≈β side true j a f b (eta b) (useTwo p b a) := by
  by_cases l : ∃ z, b ≈β lam z
  · obtain ⟨z,e⟩ := l
    have h := e.trans ((etaLam z).symm.trans (etaCongr e.symm))
    have d := twoCongr (delayed alt.2.1).1 (Conv.refl b) h
    exact changeSides ((Conv.refl _).app (checkCongr _ _ _ d))
      ((Conv.refl _).app (checkCongr _ _ _ d))
  have r : Rigid b := fun z h => l ⟨z,h⟩
  rw [strip ca r,strip ca r]
  exact ⟨fun u => ⟨u.1,closedHit cx law alt cb (pin u.1) (.inr rfl)⟩,
    fun u => ⟨u.1,closedHit cx law alt cb (pin u.1) (.inl rfl)⟩⟩

theorem lose {c} (hc : Markers 2 c) (cx : Closed x) (law : OnAbstractions x) (non : ¬ Broad x) :
    ¬ Point Closed 2 c x := by
  obtain ⟨p,f,alt⟩ := alteration cx law non
  obtain ⟨g,j,fg,fj,pin⟩ := specifyOnAbstractions cx law
  have d : Data 2 (v 0) := ⟨by simp,trivial⟩
  have u : Data 2 (eta (v 0)) := by simp [Data,eta,wk,Head]
  have w := alt.2.1
  have np := alt.1
  have i := valid false fg w d np
  have k := valid true fj w d np
  have l := valid false fg w u np
  have m := valid true fj w u np
  intro point
  have e := point _ _ _ _ i k l m (by
    intro z hz
    rw [Universal.deedRow i k hc,Universal.deedRow l m hc]
    simp only [read w np,subEta,sub]
    have cl (i) (y : i < 2) : Closed (z ⬝ c i) := ⟨hz,hc.closed i y⟩
    exact agreeClosed cx law alt (cl 1 (by decide)) (cl 0 (by decide)) (pin _ (cl 1 (by decide))).mp)
  simp only [Probe.originalRow,read w np,subEta,sub,first cx,tail (Nat.lt_succ_self 0)] at e
  rw [strip cx (rigidVar 0),strip cx (rigidVar 0),recognize cx law non,recognize cx law non] at e
  have yes := (pin x cx).mpr (.inl (.refl _))
  have no := e.mpr ⟨yes,(boxForce ..).trans alt.2.2.1⟩
  exact alt.2.2.2.1 ((boxForce ..).symm.trans no.2)

/-- For all closed candidates and common arities above one, recovery
forces the universal law to extend from k I to arbitrary arguments
whenever the delay is an abstraction. The data may be open. -/
theorem necessary {n c} (hc : Markers (n+2) c) (cx : Closed x)
    (point : Point Closed (n+2) c x) : OnAbstractions x → Broad x := by
  intro law
  apply Classical.byContradiction
  intro non
  exact lose (selectors 2) cx law non ((Arity.allArities hc (selectors 2) cx).mp point)

theorem diagonal (cx : Closed x) :
    Accept x (eta (v 0)) (v 0 ⬝ ident) ↔ OnAbstractions x := by
  constructor
  · intro g k p e d
    have r := g.inst (one k)
    simp only [query,sub,subEta,one,fixed cx,fixed DeedProbe.safeI.1] at r
    have y := ((Conv.refl x).app e).app d
    exact (changeSides (y.app d) (y.app (etaCongr d))).mp r
  · intro law
    apply law _ _ (etaLam _)
    exact (Par.beta (idle _) (idle _)).conv

theorem independent (cx : Closed x) :
    Accept x (eta (v 0)) (v 1) ↔ Broad x := by
  constructor
  · intro g k p
    have r := g.inst (push k (one p))
    simp only [query,sub,subEta,fixed cx] at r
    exact r
  · exact fun h => h _ _

/-- A necessary equivalence between two fixed open tests. -/
theorem twoTests {n c} (hc : Markers (n+2) c) (cx : Closed x)
    (point : Point Closed (n+2) c x) :
    Accept x (eta (v 0)) (v 0 ⬝ ident) ↔ Accept x (eta (v 0)) (v 1) :=
  ⟨fun h => (independent cx).mpr (necessary hc cx point ((diagonal cx).mp h)),
    fun h => (independent cx).mp h _ _⟩

end FrontierResearch.Hierarchy.Terminal
