import FrontierResearch.Semidecision.Answer

/-! Check finite positive witnesses by executing scripts. A mismatch
means an idle step. Even a malformed script can only produce reducts. -/
namespace FrontierResearch.Semi
open T Diagram Diagonal Universal
local infixl:72 " ⬝ " => T.ap

inductive Step where
  | idle
  | abs (p : Step)
  | app (f a : Step)
  | contract (b a : Step)

def Step.apply : Step → T → T
  | .abs b,lam p => lam (b.apply p)
  | .app f a,ap p q => ap (f.apply p) (a.apply q)
  | .contract b a,ap (lam p) q => sub (one (a.apply q)) (b.apply p)
  | _,t => t

theorem Step.sound (s : Step) (t) : Par t (s.apply t) := by
  induction s generalizing t with
  | idle => exact FrontierResearch.idle _
  | abs _ ih =>
    cases t with
    | lam => exact .abs (ih _)
    | _ => exact FrontierResearch.idle _
  | app _ _ f a =>
    cases t with
    | ap => exact .app (f _) (a _)
    | _ => exact FrontierResearch.idle _
  | contract _ _ b a =>
    cases t with
    | ap p _ =>
      cases p with
      | lam => exact .beta (b _) (a _)
      | _ => exact FrontierResearch.idle _
    | _ => exact FrontierResearch.idle _

theorem stepExists {p q} (h : Par p q) : ∃ s : Step, s.apply p = q := by
  induction h with
  | var => exact ⟨.idle,rfl⟩
  | abs _ ih => obtain ⟨s,rfl⟩ := ih; exact ⟨.abs s,rfl⟩
  | app _ _ f a =>
    obtain ⟨s,rfl⟩ := f
    obtain ⟨t,rfl⟩ := a
    exact ⟨.app s t,rfl⟩
  | beta _ _ f a =>
    obtain ⟨s,rfl⟩ := f
    obtain ⟨t,rfl⟩ := a
    exact ⟨.contract s t,rfl⟩

def follow (p : T) (ss : List Step) := ss.foldl (fun t s => s.apply t) p

theorem follows (p ss) : p ≈β follow p ss := by
  induction ss generalizing p with
  | nil => exact .refl _
  | cons s ss ih => exact (s.sound p).conv.trans (ih _)

theorem runExists {p q k} (h : Run k p q) : ∃ ss, follow p ss = q := by
  induction h with
  | nil => exact ⟨[],rfl⟩
  | step a _ ih =>
    obtain ⟨s,rfl⟩ := stepExists a
    obtain ⟨ss,rfl⟩ := ih
    exact ⟨s::ss,rfl⟩

abbrev Script := List Step × List Step
def joinTest (p q : T) (s : Script) := decide (follow p s.1 = follow q s.2)

theorem joined (p q) : p ≈β q ↔ ∃ s, joinTest p q s = true := by
  simp only [joinTest,decide_eq_true_eq]
  constructor
  · rintro ⟨_,_,_,a,b⟩
    obtain ⟨l,h⟩ := runExists a
    obtain ⟨r,k⟩ := runExists b
    exact ⟨(l,r),h.trans k.symm⟩
  · rintro ⟨s,h⟩
    exact (follows p s.1).trans (h.symm ▸ (follows q s.2).symm)

def nonLam : T → Bool
  | lam _ => false
  | _ => true

def normalAt (m : Nat) : T → Bool
  | v i => decide (i < m)
  | ap f a => nonLam f && normalAt m f && normalAt m a
  | lam b => normalAt (m+1) b

theorem nonLamIff (p) : nonLam p = true ↔ Head p := by cases p <;> simp [Head,nonLam]

theorem normalAtIff (p m) : normalAt m p = true ↔ Scope m p ∧ Normal p := by
  induction p generalizing m with
  | v => simp [normalAt]
  | lam _ ih => simp [normalAt,ih]
  | ap f a l r =>
    simp only [normalAt,Bool.and_eq_true,nonLamIff,l,r,Scope,Normal]
    exact ⟨fun ⟨⟨h,b,d⟩,j,k⟩ => ⟨⟨b,j⟩,h,d,k⟩,fun ⟨⟨b,j⟩,h,d,k⟩ => ⟨⟨h,b,d⟩,j,k⟩⟩

def cleanTest (whole : Bool) (m : Nat) (p : T) :=
  normalAt m p && nonLam p && decide (etaCount (if whole then wrap m p else p) = 0)

def fragment (whole : Bool) (m : Nat) := if whole then CleanInput m else CleanBody m

theorem cleanIff (w m p) : cleanTest w m p = true ↔ fragment w m p := by
  cases w <;> simp only [cleanTest,Bool.and_eq_true,normalAtIff,nonLamIff,decide_eq_true_eq,
    countZero,fragment,CleanInput,CleanBody,Input,Neutral,Bool.false_eq_true,↓reduceIte] <;>
    exact and_congr ⟨fun ⟨⟨a,b⟩,j⟩ => ⟨a,j,b⟩,fun ⟨a,j,b⟩ => ⟨⟨a,b⟩,j⟩⟩ Iff.rfl

def verify (w : Bool) (m : Nat) (c : Env) (s p q : T) (j : Script) :=
  cleanTest w m p && cleanTest w m q && decide (p ≠ q) &&
    joinTest (normalized c p ⬝ s) (normalized c q ⬝ s) j

theorem verified {w m x c s} (h : Separating (fragment w m) m x) :
    ¬ Enough (fragment w m) m c x s ↔ ∃ p q j, verify w m c s p q j = true := by
  rw [witness h]
  simp only [verify,Bool.and_eq_true,cleanIff,decide_eq_true_eq,Solves,joined]
  constructor
  · rintro ⟨p,q,a,b,d,j,l⟩
    exact ⟨p,q,j,⟨⟨a,b⟩,d⟩,l⟩
  · rintro ⟨p,q,j,⟨⟨a,b⟩,d⟩,l⟩
    exact ⟨p,q,a,b,d,j,l⟩

def equivalent (p q u w : T) :=
  ∀ j : Script, ∃ k l : Script,
    (joinTest p q j = true → joinTest u w k = true) ∧
    (joinTest u w j = true → joinTest p q l = true)

theorem sameIff (p q u w) : equivalent p q u w ↔ (p ≈β q ↔ u ≈β w) := by
  rw [joined,joined]
  constructor
  · intro h
    constructor
    · rintro ⟨j,e⟩
      obtain ⟨k,_,f,_⟩ := h j
      exact ⟨k,f e⟩
    · rintro ⟨j,e⟩
      obtain ⟨_,l,_,f⟩ := h j
      exact ⟨l,f e⟩
  · intro h j
    by_cases g : ∃ s, joinTest p q s = true
    · obtain ⟨k,e⟩ := h.mp g
      obtain ⟨l,a⟩ := g
      exact ⟨k,l,fun _ => e,fun _ => a⟩
    · exact ⟨j,j,fun e => (g ⟨j,e⟩).elim,fun e => (g (h.mpr ⟨j,e⟩)).elim⟩

theorem probeForm {n c x s} (hc : Markers (n+2) c) (w) :
    Enough (fragment w (n+2)) (n+2) c x s ↔
      ∀ p q, cleanTest w (n+2) p = true → cleanTest w (n+2) q = true →
        equivalent (sub (Probe.readings s c) p) (sub (Probe.readings s c) q)
          (sub (row (n+1) x) p) (sub (row (n+1) x) q) := by
  simp only [cleanIff,sameIff]
  apply Probe.singletonIff hc
  · intro p h
    cases w <;> exact h.1
  · obtain ⟨a,b,_,g⟩ := Probe.controls n x
    cases w
    · exact ⟨_,_,a.body,b.body,g⟩
    · exact ⟨_,_,a,b,g⟩

theorem pointForm (m c x) :
    Candidate.Point Closed m c x ↔
      ∀ p q u w, Input m p → Input m q → Input m u → Input m w →
        (∀ s, Closed s → equivalent (normalized c p ⬝ s) (normalized c q ⬝ s)
          (normalized c u ⬝ s) (normalized c w ⬝ s)) →
        equivalent (wrap m p ⬝ x) (wrap m q ⬝ x) (wrap m u ⬝ x) (wrap m w ⬝ x) := by
  simp only [Candidate.Point,Solves,sameIff]

end FrontierResearch.Semi
