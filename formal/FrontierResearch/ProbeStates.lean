import FrontierResearch.ProbeBinary

/-! Generate the values of one body at a time. Only the outermost
application can create a new eta redex when the prefix is restored. -/
namespace FrontierResearch.Probe
open T Diagram Universal
local infixl:72 " ⬝ " => T.ap

structure Tag where
  uses : Prop
  bare : Prop
  safe : Prop

def tag (p : T) : Tag := ⟨Occurs 0 p,p = v 0,rootEta p = 0⟩
def combine (a b : Tag) : Tag := ⟨a.uses ∨ b.uses,False,b.bare → a.uses⟩

theorem tagApp (p q) : tag (p ⬝ q) = combine (tag p) (tag q) := by
  have ok : rootEta (p ⬝ q) = 0 ↔ (q = v 0 → Occurs 0 p) := by
    rw [rootZero]
    constructor
    · rintro h rfl
      apply Classical.byContradiction
      intro bad
      obtain ⟨f,e⟩ := Observe.absent.mp bad
      exact h f (by rw [e])
    · rintro h f he
      obtain ⟨e,rfl⟩ := T.ap.inj he
      exact Observe.absent.mpr ⟨_,e⟩ (h rfl)
  simp [tag,combine,ok]

theorem cleanIff {n p} :
    CleanInput (n+1) p ↔ CleanBody (n+1) p ∧ (tag p).safe := by
  refine ⟨fun h => ⟨h.body,?_⟩,fun ⟨b,a⟩ => wholeOfRoot b a⟩
  have e := h.2
  clear h
  change rootEta p = 0
  induction n with
  | zero => exact (rootZero _).mpr e.2
  | succ n ih => exact ih e.1

variable {ι : Type}

/-- Three positive generation rules. Literals are clean abstraction
arguments, allowed to mention slots. No slot values are normalized. -/
inductive Reach (m : Nat) (r : Env) (d : ι → Env) : Tag → T → (ι → T) → Prop
  | slot (i) : i < m → Reach m r d (tag (v i)) (r i) (fun j => d j i)
  | mul : Reach m r d a t v₁ → Reach m r d b u v₂ →
      Reach m r d (combine a b) (t ⬝ u) (fun j => v₁ j ⬝ v₂ j)
  | lit : Reach m r d a t w → Literal m l →
      Reach m r d (combine a (tag l)) (t ⬝ sub r l) (fun j => w j ⬝ sub (d j) l)

theorem generate {m p} (r : Env) (d : ι → Env) (hp : CleanBody m p) :
    Reach m r d (tag p) (sub r p) (fun j => sub (d j) p) := by
  induction p with
  | v i => exact .slot _ hp.1.1
  | lam _ => exact (hp.1.2.1 _ rfl).elim
  | ap f t ih it =>
    have hf : CleanBody m f := ⟨⟨hp.1.1.1,hp.1.2.2.1,hp.1.2.2.2.1⟩,hp.2.1⟩
    rw [tagApp]
    by_cases h : Head t
    · exact .mul (ih hf) (it ⟨⟨hp.1.1.2,h,hp.1.2.2.2.2⟩,hp.2.2⟩)
    · have l : ∃ u, t = lam u := Classical.byContradiction
        fun no => h fun u e => no ⟨u,e⟩
      exact .lit (ih hf) ⟨hp.1.1.2,hp.1.2.2.2.2,hp.2.2,l⟩

theorem Reach.realize {m r d k t w} (h : Reach (ι:=ι) m r d k t w) :
    ∃ p, CleanBody m p ∧ tag p = k ∧ sub r p = t ∧ (fun j => sub (d j) p) = w := by
  induction h with
  | slot i hi => exact ⟨v i,⟨⟨hi,by simp [Head],trivial⟩,trivial⟩,rfl,rfl,rfl⟩
  | mul _ _ a b =>
    obtain ⟨p,hp,rfl,rfl,rfl⟩ := a
    obtain ⟨q,hq,rfl,rfl,rfl⟩ := b
    exact ⟨_,cleanApp hp hq.1.1 hq.1.2.2 hq.2,tagApp p q,rfl,rfl⟩
  | lit _ hl a =>
    obtain ⟨p,hp,rfl,rfl,rfl⟩ := a
    exact ⟨_,cleanApp hp hl.1 hl.2.1 hl.2.2.1,tagApp _ _,rfl,rfl⟩

def Seen (m : Nat) (r : Env) (d : ι → Env) (accept : Tag → Prop) (t : T) (w : ι → T) :=
  ∃ k, Reach m r d k t w ∧ accept k

def Filter (m : Nat) (accept : Tag → Prop) (good : T → Prop) :=
  ∀ p, good p ↔ CleanBody m p ∧ accept (tag p)

theorem allBodies (m) : Filter m (fun _ => True) (CleanBody m) :=
  fun _ => ⟨fun h => ⟨h,trivial⟩,And.left⟩

theorem safeBodies (n) : Filter (n+1) Tag.safe (CleanInput (n+1)) := fun _ => cleanIff

theorem seenIff {m r d accept good t w} (ok : Filter m accept good) :
    Seen (ι:=ι) m r d accept t w ↔
      ∃ p, good p ∧ sub r p = t ∧ (fun j => sub (d j) p) = w := by
  constructor
  · rintro ⟨k,h,a⟩
    obtain ⟨p,b,rfl,rfl,rfl⟩ := h.realize
    exact ⟨_,(ok p).mpr ⟨b,a⟩,rfl,rfl⟩
  · rintro ⟨p,g,rfl,rfl⟩
    obtain ⟨b,a⟩ := (ok p).mp g
    exact ⟨_,generate r d b,a⟩

end FrontierResearch.Probe
