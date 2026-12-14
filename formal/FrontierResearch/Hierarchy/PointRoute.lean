import FrontierResearch.Hierarchy.PointReset

/-! A structural traversal of normal syntax. Only temporary calculations
of a second field can have dummy assignments. The actual interpretation
of a term is needed only when there are no such assignments. -/
namespace FrontierResearch.Hierarchy.Fork
open T Rows Trace Plotkin Contexts
local infixl:72 " ⬝ " => T.ap

inductive Role where
  | name (i : Nat)
  | target
  | dummy
  deriving DecidableEq

abbrev Cast := Nat → Role

def Role.shift : Role → Role
  | .name i => .name (i+1)
  | r => r

def Role.term (n k : Nat) : Role → T
  | .name i => v i
  | .target => proxy n k
  | .dummy => pad k

def Role.orig (n : Nat) : Role → T
  | .name i => v i
  | .target => eta (v n)
  | .dummy => ident

def Role.valid (n : Nat) : Role → Prop
  | .name i => i < n+4 ∧ Ordinary n i ∧ i ≠ n+2
  | _ => True

def Fits (n) (ρ : Cast) := ∀ i, (ρ i).valid n
def Clear (ρ : Cast) := ∀ i, ρ i ≠ .dummy

def castUp (ρ : Cast) : Cast
  | 0 => .name 0
  | i+1 => (ρ i).shift

def castPad (ρ : Cast) : Cast
  | 0 => .dummy
  | i+1 => ρ i

def assigned (n k : Nat) (ρ : Cast) : Env := fun i => (ρ i).term n k

def selected (ρ : Cast) : T → Bool
  | v i => decide (ρ i = .dummy)
  | t ⬝ _ => selected ρ t
  | lam p => selected (castPad ρ) p

def bare (ρ : Cast) : T → Bool
  | v i => decide (ρ i = .target)
  | _ => false

def route (n : Nat) (ρ : Cast) : T → T
  | v i => (ρ i).orig n
  | lam p => lam (route (n+1) (castUp ρ) p)
  | t ⬝ p => (if bare ρ t then choice n (selected ρ p) else route n ρ t) ⬝ route n ρ p

variable {n k m : Nat} {ρ : Cast} {p q t u : T}

theorem Fits.up (h : Fits n ρ) : Fits (n+1) (castUp ρ) := by
  intro i
  cases i with
  | zero => simp [castUp,Role.valid,Ordinary]
  | succ j =>
    have g := h j
    cases v : ρ j <;> simp [castUp,v,Role.shift,Role.valid,Ordinary] at g ⊢
    omega

theorem Fits.pad (h : Fits n ρ) : Fits n (castPad ρ) := by
  intro i
  cases i with
  | zero => trivial
  | succ j => exact h j

theorem Clear.up (h : Clear ρ) : Clear (castUp ρ) := by
  intro i
  cases i with
  | zero => simp [castUp]
  | succ j =>
    have g := h j
    cases v : ρ j <;> simp_all [castUp,Role.shift]

theorem Clear.outside (h : Clear ρ) (a : Head t) (g : Normal t) : selected ρ t = false := by
  induction t with
  | v i => simp [selected,h i]
  | lam => exact (a _ rfl).elim
  | ap f _ ih _ =>
    exact ih g.1 g.2.1

theorem assignedUp (n k ρ) : assigned (n+1) k (castUp ρ) = ext (assigned n k ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ j =>
    cases v : ρ j <;> simp only [assigned,castUp,Role.shift,v,Role.term,ext]
    · rfl
    · exact (proxyRen n k).symm
    · exact (fixedRen (DeedProbe.safeConst (2*k)).1 _).symm

theorem underPad (n k ρ p) :
    sub (assigned n k ρ) (lam p) ⬝ pad k ≈β sub (assigned n k (castPad ρ)) p := by
  rw [sub]
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subSub]
  have eq : (fun i => sub (one (pad k)) (ext (assigned n k ρ) i)) = assigned n k (castPad ρ) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact dropWk _ _
  rw [eq]
  exact .refl _

theorem bareEq (h : bare ρ t = true) (n k) :
    sub (assigned n k ρ) t = proxy n k ∧ selected ρ t = false := by
  cases t with
  | v i =>
    simp only [bare,decide_eq_true_eq] at h
    simp [assigned,h,Role.term,selected]
  | ap | lam => cases h

def Shape (n k : Nat) (ρ : Cast) (t p : T) :=
  Head t → if bare ρ t then p = proxy n k else
    if selected ρ t then ∃ i, p = wrap i ident ∧ i ≤ 2*k ∧ 2*k ≤ i + ht t
    else Open n p

def Main (n k : Nat) (ρ : Cast) (t : T) :=
  ∃ p q, Render n (sub (assigned n k ρ) t) p q ∧
    (Clear ρ → q = route n ρ t) ∧ Shape n k ρ t p

def Built (n k : Nat) (ρ : Cast) (t : T) :=
  Main n k ρ t ∧ ∀ m, ht t < m → m ≤ k →
    Field n (trial n k m (sub (assigned n k ρ) t)) (selected ρ t)

theorem finishHead (a : Head t) (h : Main n k ρ t) : Built n k ρ t := by
  refine ⟨h,fun m l g => ?_⟩
  obtain ⟨p,q,r,_,w⟩ := h
  specialize w a
  cases b : bare ρ t with
  | true =>
    obtain ⟨e,d⟩ := bareEq b n k
    rw [e,d]
    cases m with
    | zero => omega
    | succ j => exact proxyField ..
  | false =>
    simp only [b,Bool.false_eq_true,if_false] at w
    cases j : selected ρ t with
    | false =>
      simp only [j,Bool.false_eq_true,if_false] at w
      exact .ofRead (ready r w k m).1
    | true =>
      simp only [j,if_true] at w
      obtain ⟨i,rfl,d,e⟩ := w
      have x := r.agree
      rw [fixed (DeedProbe.safeConst i).1] at x
      exact (clearField (m:=m) (by omega) d).change (trialCongr n k m x)

theorem buildVar (h : Fits n ρ) (k i : Nat) : Built n k ρ (v i) := by
  apply finishHead (by simp [Head])
  have hl := h i
  cases g : ρ i <;> simp [Main,sub,assigned,Shape,bare,selected,route,g,Role.term,Role.orig]
  · rw [g] at hl
    exact ⟨_,_,Render.var hl.1 hl.2.1,fun _ => rfl, fun _ => Open.var hl.1 hl.2.2⟩
  · exact ⟨_,_,rendered n k,fun _ => rfl,fun _ => rfl⟩
  · exact ⟨_,_,wide (n:=n) (2*k),fun c => (c i g).elim,
      fun _ => ⟨_,rfl,Nat.le_refl _,Nat.le_refl _⟩⟩

theorem buildLam (u : Built (n+1) k (castUp ρ) t) (d : Built n k (castPad ρ) t) :
    Built n k ρ (lam t) := by
  constructor
  · obtain ⟨p,q,a,l,_⟩ := u.1
    rw [assignedUp] at a
    exact ⟨_,_,a.abs,fun h => congrArg lam (l h.up),fun j => (j _ rfl).elim⟩
  · intro m h g
    rw [ht] at h
    cases m with
    | zero => omega
    | succ m =>
      rw [trialNext]
      exact (d.2 m (by omega) (by omega)).change (trialCongr _ _ _ (underPad ..).symm)

theorem buildApp (a : Head t) (b : Normal t) (h : ht (t ⬝ u) < k)
    (l : Built n k ρ t) (r : Built n k ρ u) : Built n k ρ (t ⬝ u) := by
  apply finishHead (by simp [Head])
  rw [ht] at h
  obtain ⟨p,q,y,g,z⟩ := l.1
  obtain ⟨p',q',y',g',_⟩ := r.1
  specialize z a
  have z0 : bare ρ (t ⬝ u) = false := rfl
  have z1 : selected ρ (t ⬝ u) = selected ρ t := rfl
  cases f : bare ρ t with
  | true =>
    obtain ⟨e,d⟩ := bareEq f n k
    simp only [Main,sub,route,Shape,z0,z1,f,e,d,Bool.false_eq_true,if_false,if_true]
    obtain ⟨s,j,o⟩ := fire y' (r.2 k (by omega) (Nat.le_refl _))
    exact ⟨_,_,j,fun c => by rw [g' c],fun _ => o⟩
  | false =>
    simp only [f,Bool.false_eq_true,if_false] at z
    cases e : selected ρ t with
    | false =>
      simp only [Main,sub,route,Shape,z0,z1,f,e,Bool.false_eq_true,if_false] at z ⊢
      exact ⟨_,_,y.app z y',fun c => by rw [g c,g' c],fun _ => z.app y'.safe⟩
    | true =>
      simp only [Main,sub,route,Shape,z0,z1,f,e,Bool.false_eq_true,if_false,if_true] at z ⊢
      obtain ⟨i,rfl,d,w⟩ := z
      cases i with
      | zero => omega
      | succ i =>
        have j := y.agree
        rw [fixed (DeedProbe.safeConst _).1] at j
        have k' : wrap i ident ≈β sub (assigned n k ρ) t ⬝ sub (assigned n k ρ) u := by
          apply Conv.trans _ (j.app (.refl _))
          apply Conv.symm
          apply Conv.trans (Par.beta (idle _) (idle _)).conv
          rw [fixed (DeedProbe.safeConst _).1]
          exact .refl _
        have v := wide (n:=n) i
        refine ⟨_,_,⟨v.safe,v.read,v.agree.trans k'⟩,?_,fun _ => ?_⟩
        · intro c
          rw [c.outside a b] at e
          contradiction
        · exact ⟨i,rfl,by omega,by rw [ht]; omega⟩

theorem build (a : Fits n ρ) (b : Normal t) (h : ht t < k) : Built n k ρ t := by
  induction t generalizing n ρ with
  | v i => exact buildVar a k i
  | lam _ ih =>
    rw [ht] at h
    exact buildLam (ih a.up b (by omega)) (ih a.pad b (by omega))
  | ap _ _ l r =>
    apply buildApp b.1 b.2.1 h
    · exact l a b.2.1 (by rw [ht] at h; omega)
    · exact r a b.2.2 (by rw [ht] at h; omega)

end FrontierResearch.Hierarchy.Fork
