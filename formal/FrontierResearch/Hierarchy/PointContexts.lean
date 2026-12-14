import FrontierResearch.Hierarchy.PointSeparate

/-! A necessary rule for any two certified contexts. Only input
equations of the required exact common arity are used. -/
namespace FrontierResearch.Hierarchy.Contexts
open T Rows Plotkin Trace Candidate Coupled Exposure
open Terminal (useTwo twoSub twoCongr Alter alterWith box boxData boxForce)
local infixl:72 " ⬝ " => T.ap

variable {a b f p t g j x : T} {d e : Template}

def side (d : Template) (g a f b t p) := b ⬝ atName a g ⬝ probe d a (box f b t) p
def term (d : Template) (g f t p) := side d g (v 1) f (v 0) t p

theorem valid (d : Template) (fg : Data 1 g) (fs : Scope 2 f) (dt : Data 2 t) (np : Data 2 p) :
    Input 2 (term d g f t p) := by
  have a : Data 2 (atName (v 1) g) :=
    ⟨scopeSub fg.1 (fun _ _ => by simp),subNormal fg.2 fg.1 (fun _ _ => by simp [Neutral,Head])⟩
  have c := probeValid d (a:=v 1) (by simp [Input,Neutral,Head]) (boxData fs dt) np
  simp [term,side,Input,Neutral,Head,a.1,a.2,c.1,c.2]

theorem read (fs : Scope 2 f) (np : Data 2 p) (d g t σ) :
    sub σ (term d g f t p) =
      side d g (σ 1) f (σ 0) (sub σ t) (useTwo p (σ 0) (σ 1)) := by
  have y : sub σ p = useTwo p (σ 0) (σ 1) := by
    apply agree np.1
    intro i hi
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ => omega
  simp only [term,side,box,sub,atSub,probeSub,twoSub (delayed fs).1,y]

theorem strip (ca : Closed a) (r : Rigid b) (d e : Template) (g j f t p) :
    side d g a f b t p ≈β side e j a f b t p ↔
    Holds g j a ∧ Same d e a (funPart (box f b t)) (argPart p) := by
  rw [← probeIff ca]
  constructor
  · intro z
    have l := cancel (rigidApp r _) (rigidApp r _) z
    exact ⟨(cancel r r l.1).2,l.2⟩
  · rintro ⟨x,y⟩
    exact ((Conv.refl _).app x).app y

theorem closedHit (cx : Closed x) (law : Diag d e x) (alt : Alter x p f)
    (ca : Closed a) (cb : Closed b) (choice : a ≈β x ∨ Free d e a) (q : t = b ∨ t = eta b) :
    Same d e a (funPart (box f b t)) (argPart (useTwo p b a)) := by
  rcases choice with y|y
  · apply (sameCongr d e y (.refl _) (.refl _)).mpr
    obtain ⟨np,s,h,_,ok⟩ := alt
    have r := h.inst (one b)
    simp only [twoSub s,twoSub np.1,subEta,sub,one,fixed cx] at r
    have c : useTwo f b t ≈β useTwo f b (eta b) := by
      rcases q with rfl|rfl
      · exact ok _ cb
      · exact .refl _
    exact diagonal cx law _ _ ((boxForce f b t).trans
      (c.trans (r.trans (twoCongr np.1 (.refl b) y.symm))))
  · exact independent ca y _ _

theorem agreeClosed (cx : Closed x) (law : Diag d e x) (alt : Alter x p f)
    (ca : Closed a) (cb : Closed b) (pin : Holds g j a → a ≈β x ∨ Free d e a) :
    side d g a f b b (useTwo p b a) ≈β side e j a f b b (useTwo p b a) ↔
    side d g a f b (eta b) (useTwo p b a) ≈β side e j a f b (eta b) (useTwo p b a) := by
  by_cases l : ∃ z, b ≈β lam z
  · obtain ⟨z,k⟩ := l
    have h := k.trans ((etaLam z).symm.trans (etaCongr k.symm))
    have r := twoCongr (delayed alt.2.1).1 (Conv.refl b) h
    exact changeSides ((Conv.refl _).app (probeCongr _ _ _ r))
      ((Conv.refl _).app (probeCongr _ _ _ r))
  have r : Rigid b := fun z h => l ⟨z,h⟩
  rw [strip ca r,strip ca r]
  exact ⟨fun u => ⟨u.1,closedHit cx law alt ca cb (pin u.1) (.inr rfl)⟩,
    fun u => ⟨u.1,closedHit cx law alt ca cb (pin u.1) (.inl rfl)⟩⟩

theorem lose {c} (hc : Markers 2 c) (cx : Closed x) (law : Diag d e x) (non : ¬ Free d e x) :
    ¬ Point Closed 2 c x := by
  obtain ⟨p,f,alt⟩ := alterWith cx (fun s n => expose cx law non s n)
  obtain ⟨g,j,fg,fj,yes,pin⟩ := guard cx law
  have b : Data 2 (v 0) := ⟨by simp,trivial⟩
  have u : Data 2 (eta (v 0)) := by simp [Data,eta,wk,Head]
  have w := alt.2.1
  have np := alt.1
  have i := valid d fg w b np
  have k := valid e fj w b np
  have l := valid d fg w u np
  have m := valid e fj w u np
  intro point
  have eq := point _ _ _ _ i k l m (by
    intro z hz
    rw [Universal.deedRow i k hc,Universal.deedRow l m hc]
    simp only [read w np,subEta,sub]
    have cl (i) (y : i < 2) : Closed (z ⬝ c i) := ⟨hz,hc.closed i y⟩
    exact agreeClosed cx law alt (cl 1 (by decide)) (cl 0 (by decide)) (pin _ (cl 1 (by decide))))
  simp only [Probe.originalRow,read w np,subEta,sub,first cx,tail (Nat.lt_succ_self 0)] at eq
  rw [strip cx (rigidVar 0),strip cx (rigidVar 0),exactTest cx law non,exactTest cx law non] at eq
  have no := eq.mpr ⟨yes,(boxForce ..).trans alt.2.2.1⟩
  exact alt.2.2.2.1 ((boxForce ..).symm.trans no.2)

def Pass (x) := ∀ d e : Template, Diag d e x ↔ Free d e x

theorem specialize (cx : Closed x) (s : Free d e x) : Diag d e x := by
  have g := s.inst (push (v 0) (one (v 0 ⬝ ident)))
  simp only [evalSub d.scope,evalSub e.scope,subEta,sub,fixed cx] at g
  exact g

/-- Recovery forces agreement of the two fixed open substitutions
on all equations admitting the normal representatives above. -/
theorem twoTests {n c} (hc : Markers (n+2) c) (cx : Closed x)
    (point : Point Closed (n+2) c x) : Pass x := by
  intro d e
  refine ⟨fun law => Classical.byContradiction fun non => ?_,specialize cx⟩
  exact lose (selectors 2) cx law non ((Arity.allArities hc (selectors 2) cx).mp point)

end FrontierResearch.Hierarchy.Contexts
