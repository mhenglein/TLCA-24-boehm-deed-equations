import FrontierResearch.Hierarchy.PointPersistence

/-! Simultaneous survival and a fixed sequence of developments. -/
namespace FrontierResearch.Hierarchy.Permanent
open T Rows Interpolate
local infixl:72 " ⬝ " => T.ap

def Ubiquitous (p : T) := ∀ t, Frozen t → Persistent t p

variable {i n : Nat} {p q r t u : T}

theorem Frozen.combine (h : Frozen p) (j : Frozen q) : Frozen (p ⬝ q) := by
  refine ⟨⟨h.closed,j.closed⟩,by simp [Head],?_⟩
  intro z e
  cases e with
  | beta => exact (h.head _ rfl).elim
  | app f g => rw [h.step f,j.step g]

theorem Frozen.abnormal (f : Frozen t) : ¬ Normal t :=
  fun h => noZero ⟨f.closed,f.head,h⟩

def fstTest (t) := t ⬝ lam (lam (v 1))
def sndTest (t) := t ⬝ lam (lam (v 0))

theorem Frozen.fst (f : Frozen t) : Frozen (fstTest t) :=
  f.arg (by simp [Closed]) (by simp)

theorem Frozen.snd (f : Frozen t) : Frozen (sndTest t) :=
  f.arg (by simp [Closed]) (by simp)

theorem tests (f : Frozen t) (d : ¬ p ≈β q)
    (a : Agrees n p q (fstTest t)) (b : Agrees n p q (sndTest t)) :
    Persistent t p ∧ Persistent t q := by
  have l : ¬ Has (fstTest t) (sndTest t) := by
    intro h
    cases h with
    | left j => have := j.height; simp only [fstTest,ht] at this; omega
    | right j => exact f.fst.abnormal (j.normal trivial)
  have r : ¬ Has (sndTest t) (fstTest t) := by
    intro h
    cases h with
    | left j => have := j.height; simp only [sndTest,ht] at this; omega
    | right j => exact f.snd.abnormal (j.normal trivial)
  obtain ⟨u,w⟩ := both f.fst f.snd l r d a b
  exact ⟨u.part (.left .here),w.part (.left .here)⟩

theorem everyFrozen (d : ¬ p ≈β q) (a : ∀ t, Frozen t → Agrees n p q t) :
    Ubiquitous p ∧ Ubiquitous q :=
  ⟨fun _ f => (tests f d (a _ f.fst) (a _ f.snd)).1,
   fun _ f => (tests f d (a _ f.fst) (a _ f.snd)).2⟩

theorem Ubiquitous.generates (h : Ubiquitous p) : Generates p :=
  fun _ c a => h _ (frozenLoop.arg c a)

theorem collection (l : List T) (f : ∀ t ∈ l, Frozen t) :
    ∃ u, Frozen u ∧ ∀ t ∈ l, Has t u := by
  induction l with
  | nil => exact ⟨_,frozenLoop,by simp⟩
  | cons t l ih =>
    obtain ⟨u,b,g⟩ := ih (by intros; apply f; simp [*])
    refine ⟨_,(f t (by simp)).combine b,?_⟩
    intro z h
    rcases List.mem_cons.mp h with e | e
    · subst z; exact .left .here
    · exact .right (g z e)

def rounds : Nat → T → T
  | 0, p => p
  | i+1, p => dev (rounds i p)

theorem advance (h : Par p q) (i) : Par (rounds i p) (rounds i q) := by
  induction i with
  | zero => exact h
  | succ i ih => exact triangle (triangle ih)

theorem more (i j p) : Run j (rounds i p) (rounds (i+j) p) := by
  induction j with
  | zero => exact .nil
  | succ j ih =>
    have h := ih.cat (Run.step (triangle (idle _)) .nil)
    rw [Nat.add_comm 1] at h
    exact h

theorem cofinal (h : Run i p q) : Run i q (rounds i p) := by
  induction h with
  | nil => exact .nil
  | @step p q i r a tail ih =>
    have g := ih.cat (Run.step (advance (triangle a) i) .nil)
    have e : rounds i (dev p) = dev (rounds i p) := by
      clear ih g tail
      induction i with
      | zero => rfl
      | succ i l => exact congrArg dev l
    rw [Nat.add_comm 1,e] at g
    exact g

theorem Persistent.cofinalTail (a : Persistent t p) :
    ∃ i, ∀ j, i ≤ j → Stays t (rounds j p) := by
  obtain ⟨i,_,h,k⟩ := a
  refine ⟨i,?_⟩
  intro j e
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le e
  exact fun m => k (((cofinal h).cat (more i r p)).cat m)

theorem Ubiquitous.together (a : Ubiquitous p) (l : List T) (f : ∀ t ∈ l, Frozen t) :
    ∃ i, ∀ j, i ≤ j → ∀ {k q}, Run k (rounds j p) q → ∀ t ∈ l, Has t q := by
  obtain ⟨_,g,h⟩ := collection l f
  obtain ⟨i,e⟩ := (a _ g).cofinalTail
  exact ⟨i,fun j d _ _ m t b => (h t b).trans (e j d m)⟩

end FrontierResearch.Hierarchy.Permanent
