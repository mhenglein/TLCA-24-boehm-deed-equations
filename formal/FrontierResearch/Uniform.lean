import FrontierResearch.Beta
namespace FrontierResearch
open T

/-- Free variables behave like opaque constants for parallel reduction if
their images cannot turn into lambdas or change in a round. -/
def Inert (s : Env) := ∀ i, (∀ b, s i ≠ lam b) ∧ ∀ u, Par (s i) u → u = s i

def delta := lam (ap (v 0) (v 0))
def loop := ap delta delta
def tower : Nat → T
  | 0 => lam (v 0)
  | k+1 => lam (tower k)
def tag (k : Nat) := ap loop (tower k)
def labels (k : Nat) : Env := fun i => tag (k+i)

theorem tagClosed (k) : Closed (tag k) := by
  have e : ∀ n, Scope n (tower k) := by
    induction k with
    | zero => simp [tower]
    | succ _ ih => simp [tower,ih]
  simp [Closed,tag,loop,delta,e]

theorem loopStill {u} (j : Par loop u) : u = loop := by
  have d : ∀ {u}, Par delta u → u = delta := by
    intro u h
    cases h with
    | abs a => cases a with
      | app b c => cases b; cases c; rfl
  cases j with
  | app h k => rw [d h,d k]; rfl
  | beta h k =>
    rw [d k]
    cases h with
    | app a b => cases a; cases b; rfl

theorem tagStill {u k} (j : Par (tag k) u) : u = tag k := by
  have a : ∀ {u}, Par (tower k) u → u = tower k := by
    clear j
    induction k with
    | zero =>
      intro u h
      cases h with
      | abs g => cases g; rfl
    | succ k ih =>
      intro u h
      cases h with
      | abs g => rw [ih g]; rfl
  cases j with
  | app h k => rw [loopStill h,a k]; rfl

def Tagged (k : Nat) (s : Env) :=
  (∀ i, (∃ j, s i = v j) ∨ ∃ l, k ≤ l ∧ s i = tag l) ∧ Function.Injective s

def lead : T → Nat
  | lam b => lead b + 1
  | _ => 0

theorem towerLead (k) : lead (tower k) = k+1 := by
  induction k <;> simp_all [tower,lead]

theorem labelsTagged (k) : Tagged k (labels k) := by
  refine ⟨fun i => .inr ⟨k+i, by omega,rfl⟩, ?_⟩
  intro i j h
  simp only [labels,tag,ap.injEq] at h
  have e := congrArg lead h.2
  simp [towerLead] at e
  exact e

theorem Tagged.lift {s k} (h : Tagged k s) : Tagged k (ext s) := by
  have nz : ∀ i, v 0 ≠ ren Nat.succ (s i) := by
    intro i
    cases s i <;> simp
  constructor
  · intro i
    cases i with
    | zero => exact .inl ⟨0,rfl⟩
    | succ i =>
      rcases h.1 i with ⟨j,e⟩|⟨l,d,e⟩
      · exact .inl ⟨j+1, by simp [ext,e]⟩
      · exact .inr ⟨l,d, by simp [ext,e,fixedRen (tagClosed l)]⟩
  · intro i j e
    cases i <;> cases j
    · rfl
    · exact (nz _ e).elim
    · exact (nz _ e.symm).elim
    · have a := congrArg (sub (one (v 0))) e
      simp [ext,subRen,one] at a
      exact congrArg Nat.succ (h.2 a)

theorem Tagged.inert {s k} (h : Tagged k s) : Inert s := by
  intro i
  rcases h.1 i with ⟨j,e⟩|⟨l,_,e⟩ <;> rw [e]
  · exact ⟨by simp,by intro u j; cases j; rfl⟩
  · exact ⟨by simp [tag],fun _ => tagStill⟩

theorem peel {p u s k} (hs : Tagged k s) (h : Par (sub s p) u) :
    ∃ t, Par p t ∧ sub s t = u := by
  induction p generalizing s u with
  | v i => exact ⟨_,.var i,(hs.inert i).2 _ h |>.symm⟩
  | lam b ih =>
    cases h with
    | abs a =>
      obtain ⟨_,j,rfl⟩ := ih hs.lift a
      exact ⟨_,.abs j,rfl⟩
  | ap f a ih ia =>
    simp only [sub] at h
    generalize e : sub s f = g at h
    cases h with
    | app j l =>
      rw [← e] at j
      obtain ⟨_,b,rfl⟩ := ih hs j
      obtain ⟨_,c,rfl⟩ := ia hs l
      exact ⟨_,.app b c,rfl⟩
    | beta j l =>
      cases f with
      | v i => exact ((hs.inert i).1 _ e).elim
      | ap => contradiction
      | lam b =>
        obtain ⟨_,c,rfl⟩ := ia hs l
        have eq := lam.inj e
        rw [← eq] at j
        obtain ⟨_,d,E⟩ := ih hs (.abs j)
        cases d with
        | abs g =>
          rw [← lam.inj E]
          exact ⟨_,.beta g c,(betaSub _ _ _).symm⟩



theorem liftRun {p u s k n} (hs : Tagged k s) (h : Run n (sub s p) u) :
    ∃ t, Run n p t ∧ sub s t = u := by
  induction n generalizing p with
  | zero => cases h; exact ⟨_,.nil,rfl⟩
  | succ n ih =>
    cases h with
    | step a b =>
      obtain ⟨_,c,rfl⟩ := peel hs a
      obtain ⟨_,d,e⟩ := ih b
      exact ⟨_,.step c d,e⟩

@[simp] def ht : T → Nat
  | v _ => 0
  | ap f a => max (ht f) (ht a) + 1
  | lam b => ht b + 1

theorem htRen (p r) : ht (ren r p) = ht p := by
  induction p generalizing r <;> simp_all

theorem htSub (p) {s : Env} {k} (h : ∀ i, ht (s i) ≤ k) : ht (sub s p) ≤ ht p + k := by
  induction p generalizing s with
  | v i => simpa using h i
  | ap _ _ f a =>
    have := f h
    have := a h
    simp only [ht,sub]
    omega
  | lam b ih =>
    have j : ∀ i, ht (ext s i) ≤ k := by
      intro i
      cases i <;> simp [ext,htRen,h]
    have := ih j
    simp only [ht,sub]
    omega

def grow : Nat → Nat
  | 0 => 0
  | k+1 => grow k + grow k + 1

theorem heightRound {p q k} (h : Par p q) (e : ht p ≤ k) : ht q ≤ grow k := by
  induction h generalizing k with
  | var => simp
  | app _ _ f a =>
    cases k with
    | zero => simp at e
    | succ k =>
      simp at e
      have := f (k:=k) (by omega)
      have := a (k:=k) (by omega)
      simp only [ht,grow]
      omega
  | abs _ b =>
    cases k with
    | zero => simp at e
    | succ k =>
      simp at e
      have := b e
      simp only [ht,grow]
      omega
  | @beta p q a b _ _ f g =>
    cases k with
    | zero => simp at e
    | succ k =>
      simp at e
      have := f (k:=k) (by omega)
      have j := g (k:=k) (by omega)
      have d := htSub q (s:=one b) (k:=grow k) (by intro i; cases i <;> simp [one,j])
      simp only [grow]
      omega

def bound : Nat → Nat → Nat
  | 0,k => k
  | n+1,k => bound n (grow k)

theorem heightRun {p q n k} (h : Run n p q) (e : ht p ≤ k) : ht q ≤ bound n k := by
  induction h generalizing k with
  | nil => exact e
  | step a _ ih => exact ih (heightRound a e)

theorem leadSub {s k} (h : Tagged k s) (p) : lead (sub s p) ≤ ht p := by
  induction p generalizing s with
  | v i => rcases h.1 i with ⟨j,e⟩|⟨l,_,e⟩ <;> simp [e,lead,tag]
  | ap => simp [lead]
  | lam b ih => simpa [lead] using ih h.lift

theorem noForge {s k} (h : Tagged k s) {p i} (e : ht p ≤ k)
    (a : s i = sub s p) : v i = p := by
  cases p with
  | v => exact congrArg v (h.2 a)
  | lam => exact ((h.inert i).1 _ a).elim
  | ap f b =>
    rcases h.1 i with ⟨_,j⟩|⟨l,d,j⟩
    · rw [j] at a; contradiction
    rw [j] at a
    have g := leadSub h b
    rw [← (ap.inj a).2,towerLead] at g
    simp only [ht] at e
    omega

theorem reflect {s k} (h : Tagged k s) {p q} (a : ht p ≤ k) (b : ht q ≤ k)
    (e : sub s p = sub s q) : p = q := by
  induction p generalizing q s with
  | v => exact noForge h b e
  | lam p ih =>
    cases q with
    | v => exact (noForge h a e.symm).symm
    | ap => contradiction
    | lam => exact congrArg lam (ih h.lift (by simp at a; omega) (by simp at b; omega) (lam.inj e))
  | ap f t i j =>
    cases q with
    | v => exact (noForge h a e.symm).symm
    | lam => contradiction
    | ap =>
      simp only [ht] at a b
      rw [i h (by omega) (by omega) (ap.inj e).1,
          j h (by omega) (by omega) (ap.inj e).2]

theorem largeTest {m n p q k} (a : bound m (ht p) ≤ k) (b : bound n (ht q) ≤ k)
    (j : Join m n (sub (labels k) p) (sub (labels k) q)) : Join m n p q := by
  obtain ⟨u,l,r⟩ := j
  obtain ⟨x,f,e⟩ := liftRun (labelsTagged k) l
  obtain ⟨y,g,d⟩ := liftRun (labelsTagged k) r
  have eq := reflect (labelsTagged k) (Nat.le_trans (heightRun f (Nat.le_refl _)) a)
    (Nat.le_trans (heightRun g (Nat.le_refl _)) b) (e.trans d.symm)
  cases eq
  exact ⟨_,f,g⟩

theorem uniform (p q) :
    p ≈β q ↔ ∃ m n, ∀ s : Env, (∀ i, Closed (s i)) → Join m n (sub s p) (sub s q) := by
  constructor
  · rintro ⟨m,n,u,h,j⟩
    exact ⟨m,n,fun s _ => ⟨_,h.inst s,j.inst s⟩⟩
  · rintro ⟨m,n,h⟩
    let k := max (bound m (ht p)) (bound n (ht q))
    exact ⟨m,n,largeTest (k:=k) (Nat.le_max_left ..) (Nat.le_max_right ..)
      (h (labels k) (fun _ => tagClosed _))⟩
end FrontierResearch
