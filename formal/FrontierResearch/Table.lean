import FrontierResearch.Uniform
namespace FrontierResearch
open T

/-- Index 0 denotes the innermost binder, hence the last argument. -/
@[simp] def wrap : Nat → T → T
  | 0, p => p
  | n+1,p => lam (wrap n p)

@[simp] def feed : Nat → T → Env → T
  | 0,f,_ => f
  | n+1,f,s => feed n (ap f (s n)) s

def push (t : T) (s : Env) : Env
  | 0 => t
  | i+1 => s i

@[simp] def fill : Nat → Env → Env → Env
  | 0,_,s => s
  | n+1,a,s => fill n a (push (a n) s)

theorem slot {i n} (h : i < n) (a s) : fill n a s i = a i := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases e : i < n
    · exact ih e _
    have d : ∀ j t, fill j a t j = t 0 := by
      have g : ∀ j t l, fill j a t (l+j) = t l := by
        intro j
        induction j with
        | zero => intros; rfl
        | succ j k =>
          intro t l
          rw [fill,show l+(j+1) = (l+1)+j by omega,k]; rfl
      intro j t
      simpa using g j t 0
    have : i = n := by omega
    subst i
    rw [fill,d]; rfl

theorem subFeed (n f a s) :
    sub s (feed n f a) = feed n (sub s f) (fun i => sub s (a i)) := by
  induction n generalizing f <;> simp_all

theorem feedEq {n f g} {a b : Env} (h : f ≈β g)
    (e : ∀ i, i < n → a i ≈β b i) : feed n f a ≈β feed n g b := by
  induction n generalizing f g with
  | zero => exact h
  | succ n ih => exact ih (h.app (e n (by omega))) (fun i hi => e i (by omega))

theorem plug (n p s a) :
    feed n (sub s (wrap n p)) a ≈β sub (fill n a s) p := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    have h := (Par.beta (idle (sub (ext s) (wrap n p))) (idle (a n))).conv
    rw [subSub] at h
    have e : (fun i => sub (one (a n)) (ext s i)) = push (a n) s := by
      funext i
      cases i <;> simp [one,ext,push,subRen]
    rw [e] at h
    exact (feedEq h (n:=n) (a:=a) (b:=a) (fun _ _ => .refl _)).trans (ih _)

theorem full (n p a) : feed n (wrap n p) a ≈β sub (fill n a v) p := by
  simpa using plug n p v a

def code (m : Nat) (c : Env) (f : T) : T :=
  lam (feed m (ren Nat.succ f) (fun i => ap (v 0) (ren Nat.succ (c i))))

theorem evalCode (m c f s) :
    ap (code m c f) s ≈β feed m f (fun i => ap s (c i)) := by
  unfold code
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [subFeed,sub,subRen,one,subId]
  exact .refl _

def Reads (m : Nat) (c : Env) (s : T) (a : Env) :=
  ∀ i, i < m → ap s (c i) ≈β a i

theorem readCode {m c s a} (h : Reads m c s a) (p) :
    ap (code m c (wrap m p)) s ≈β sub (fill m a v) p :=
  (evalCode ..).trans ((feedEq (.refl _) h).trans (full ..))

def markers (m : Nat) : Env := fun i => wrap m (v i)
def table (m : Nat) (a : Env) : T :=
  lam (feed m (v 0) (fun i => ren Nat.succ (a i)))

theorem dispatch (m a) : Reads m (markers m) (table m a) a := by
  intro i hi
  unfold table markers
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [subFeed,sub,subRen,one,subId]
  have h := full m (v i) a
  rw [sub,slot hi] at h
  exact h

theorem scopeRen {n m t} {r : Nat → Nat} (h : Scope n t)
    (e : ∀ i, i < n → r i < m) : Scope m (ren r t) := by
  induction t generalizing n m r with
  | v => exact e _ h
  | ap _ _ f a => exact ⟨f h.1 e,a h.2 e⟩
  | lam _ b =>
    apply b h
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (e i (by omega))

theorem scopeSub {n m t} {s : Env} (h : Scope n t)
    (e : ∀ i, i < n → Scope m (s i)) : Scope m (sub s t) := by
  induction t generalizing n m s with
  | v => exact e _ h
  | ap _ _ f a => exact ⟨f h.1 e,a h.2 e⟩
  | lam _ b =>
    apply b h
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact scopeRen (e i (by omega)) (fun _ h => Nat.succ_lt_succ h)

theorem scopeFeed {m n f} {a : Env} (h : Scope n f)
    (e : ∀ i, i < m → Scope n (a i)) : Scope n (feed m f a) := by
  induction m generalizing f with
  | zero => exact h
  | succ m ih => exact ih ⟨h,e m (by omega)⟩ (fun _ hi => e _ (by omega))

theorem tableScope {m n} {a : Env} (e : ∀ i, i < m → Scope n (a i)) :
    Scope n (table m a) := by
  apply scopeFeed (show Scope (n+1) (v 0) from Nat.zero_lt_succ _)
  exact fun i h => scopeRen (e i h) (fun _ g => Nat.succ_lt_succ g)

end FrontierResearch
