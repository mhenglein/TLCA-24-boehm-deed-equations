import FrontierResearch.Hierarchy.PointShared

/-! Pack the entire finite system into one equation with a tail
as the head. Encoded inclusion for this equation implies original
inclusion at every closed candidate. -/
namespace FrontierResearch.Hierarchy.OpenLaw
open T Trace Plotkin Rows Candidate Terminal
local infixl:72 " ⬝ " => T.ap

abbrev Tests := List (Field × Field)
abbrev Pick := Field × Field → Field
def arm (a : T) (f : Field) := lam (wk a ⬝ pattern f (wk a) (v 0))

def sequence (a b : T) (i : Pick) : Tests → T
  | [] => b
  | j :: l => sequence a b i l ⬝ arm a (i j)

def side (n) (i : Pick) (l : Tests) := sequence (v (n+1)) (v 0) i l

variable {a b p q : T} {n : Nat} {m : Env} {l : Tests}

theorem armInput (n f) : Scope (n+2) (arm (v (n+1)) f) ∧ Normal (arm (v (n+1)) f) := by
  have t := twoScope f.data.1 (n:=n+3) (b:=v 0) (t:=v (n+2)) (by simp) (by simp)
  have y : Normal (useTwo f.expr (v 0) (v (n+2))) := by
    apply f.data.valid
    intro i hi
    match i with
    | 0 | 1 => simp [push,one,Head]
    | _+2 => omega
  have z := Observe.pairScope (show Scope (n+3) (v 0) by simp) t
  have g := renNormal y Nat.succ
  exact ⟨⟨Nat.lt_succ_self _,z⟩,by simp [Head],trivial,by
    change Normal (pair (v 0) (useTwo f.expr (v 0) (v (n+2))))
    simp [pair,Head,wk,g]⟩

theorem valid (n i l) : Input (n+2) (side n i l) := by
  induction l with
  | nil => simp [side,sequence,Input,Neutral,Head]
  | cons j _ ih =>
    obtain ⟨h,g⟩ := armInput n (i j)
    exact ⟨⟨ih.1,h⟩,by simp [side,sequence,Head],ih.2.1,ih.2.2,g⟩

theorem subArm (σ a f) : sub σ (arm a f) = arm (sub σ a) f := by
  simp only [arm,sub,throughWk,Op.subst]; rfl

theorem subSide (σ n i l) : sub σ (side n i l) = sequence (σ (n+1)) (σ 0) i l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [side,sequence,sub]
    exact congr (congrArg T.ap ih) (subArm σ (v (n+1)) (i j))

theorem armIff (ca : Closed a) (f g) :
    arm a f ≈β arm a g ↔ ∀ t, a ⬝ pattern f a t ≈β a ⬝ pattern g a t := by
  unfold arm wk
  rw [fixedRen ca]
  constructor
  · intro h t
    have e := ((wrap_iff 1 _ _).mp h).inst (one t)
    simp only [sub,fixed ca,Op.subst,one] at e
    exact e
  · intro h
    exact (h (v 0)).abs

theorem rigidSequence (h : Rigid b) (a i l) : Rigid (sequence a b i l) := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact rigidApp ih _

theorem lawsIff (ca : Closed a) (r : Rigid b) (l) :
    sequence a b Prod.fst l ≈β sequence a b Prod.snd l ↔ Laws a (edges l) := by
  induction l with
  | nil =>
    exact ⟨fun _ j h => (by cases h),fun _ => .refl _⟩
  | cons j l ih =>
    constructor
    · intro h k m
      obtain ⟨u,v⟩ := cancel (rigidSequence r a Prod.fst l) (rigidSequence r a Prod.snd l) h
      cases m with
      | head => exact (armIff ca _ _).mp v
      | tail _ e => exact ih.mp u k e
    · intro h
      exact (ih.mpr (fun k m => h k (.tail _ m))).app
        ((armIff ca _ _).mpr (h _ (.head _)))

theorem original (ca : Closed a) (n l) :
    Solves (wrap (n+2) (side n Prod.fst l)) (wrap (n+2) (side n Prod.snd l)) a ↔
      Laws a (edges l) := by
  rw [Probe.originalRow,subSide,subSide,first ca,tail (show 0 < n+1 by omega),lawsIff ca (rigidVar 0)]

theorem closedHit {A : T} {σ : Env} (cA : Closed A) (a : σ (n+1) ≈β A)
    (h : Laws A (edges l)) :
    sub σ (side n Prod.fst l) ≈β sub σ (side n Prod.snd l) := by
  rw [subSide,subSide]
  have change (i : Pick) : sequence (σ (n+1)) (σ 0) i l ≈β sequence A (σ 0) i l := by
    clear h
    induction l with
    | nil => exact .refl _
    | cons j _ ih => exact ih.app (((wkCongr a).app
        ((pattern (i j)).congr (wkCongr a) (.refl _))).abs)
  apply (changeSides (change Prod.fst) (change Prod.snd)).mpr
  clear change
  induction l with
  | nil => exact .refl _
  | cons j l ih =>
    exact (ih (fun _ m => h _ (.tail _ m))).app ((armIff cA _ _).mpr (h _ (.head _)))

theorem transfer (hm : Markers (n+2) m) (ca : Closed a)
    (u : Input (n+2) p) (w : Input (n+2) q)
    (incl : EncodedInclusion m (side n Prod.fst l) (side n Prod.snd l) p q)
    (yes : Solves (wrap (n+2) (side n Prod.fst l)) (wrap (n+2) (side n Prod.snd l)) a) :
    Solves (wrap (n+2) p) (wrap (n+2) q) a := by
  have v := valid n Prod.fst l
  have z := valid n Prod.snd l
  by_cases g : ∃ t, a ≈β lam t
  · obtain ⟨t,d⟩ := g
    have j : Ground.Lambda a := ⟨ca,(etaCongr d).trans ((etaLam t).trans d.symm)⟩
    obtain ⟨A,s,h,y,r,o,f⟩ := pairLaws hm j l ((original ca n l).mp yes)
    apply f p q u w
    apply incl s y.1.1
    exact (Universal.deedRow v z hm).mpr (closedHit (σ:=fun i => s ⬝ m i) h r o)
  · have sh : Shell a := ⟨0,a,ca,.inl (fun t d => g ⟨t,d⟩),rfl⟩
    apply (twoRows sh u w).mpr
    intro i hi
    exact (relation hm v z u w).mp incl _ (taggedRow (n+1) a ca i).property
      ((twoRows sh v z).mp yes i hi)

end FrontierResearch.Hierarchy.OpenLaw
