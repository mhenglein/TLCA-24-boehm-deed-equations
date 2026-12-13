import FrontierResearch.Recovery
namespace FrontierResearch
open T

def Head (t : T) := ∀ b, t ≠ lam b

@[simp] def Normal : T → Prop
  | v _ => True
  | lam b => Normal b
  | ap f a => Head f ∧ Normal f ∧ Normal a

def Neutral (p : T) := Head p ∧ Normal p
def Input (m : Nat) (p : T) := Scope m p ∧ Neutral p
def Deed (d : T) := Closed d ∧ ∃ p, d = lam p ∧ Neutral p

@[simp] def EtaFree : T → Prop
  | v _ => True
  | ap f a => EtaFree f ∧ EtaFree a
  | lam b => EtaFree b ∧ ∀ f, b ≠ ap (ren Nat.succ f) (v 0)

structure Markers (m : Nat) (c : Env) : Prop where
  closed : ∀ i, i < m → Closed (c i)
  nf : ∀ i, i < m → Normal (c i)
  separation : (∀ i, i < m → EtaFree (c i)) ∨
    ∃ d, Closed d ∧ Reads m c d (markers m)
  distinct : ∀ i j, i < m → j < m → c i = c j → i = j

theorem wrapInj {m p q} (e : wrap m p = wrap m q) : p = q := by
  induction m with
  | zero => exact e
  | succ _ ih => exact ih (lam.inj e)

theorem selectors (m) : Markers m (markers m) := by
  have nf : ∀ n i, Normal (wrap n (v i)) := by
    intro n i
    induction n <;> simp_all
  have et : ∀ n i, EtaFree (wrap n (v i)) := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [wrap,EtaFree]
      exact ⟨ih,by cases n <;> simp⟩
  exact ⟨fun _ h => selectorClosed h,fun i _ => nf m i,.inl (fun i _ => et m i),
    fun _ _ _ _ h => v.inj (wrapInj (m:=m) h)⟩

theorem noZero {p} (h : Input 0 p) : False := by
  induction p with
  | v => have := h.1; simp at this
  | lam b => exact h.2.1 b rfl
  | ap f a ih => exact ih ⟨h.1.1,h.2.2.1,h.2.2.2.1⟩

theorem still {p q} (h : Normal p) (j : Par p q) : q = p := by
  induction j with
  | var => rfl
  | abs _ ih => rw [ih h]
  | app _ _ f a => rw [f h.2.1,a h.2.2]
  | beta => exact (h.1 _ rfl).elim

theorem uniqueNF {p q} (hp : Normal p) (hq : Normal q) (h : p ≈β q) : p = q := by
  have r : ∀ {k a b}, Normal a → Run k a b → b = a := by
    intro k a b g j
    induction j with
    | nil => rfl
    | step a _ ih =>
      cases still g a
      exact ih g
  obtain ⟨_,_,_,a,b⟩ := h
  exact (r hp a).symm.trans (r hq b)

theorem renHead {t} (h : Head t) (r) : Head (ren r t) := by
  cases t <;> simp_all [Head]

theorem renNormal {t} (h : Normal t) (r) : Normal (ren r t) := by
  induction t generalizing r with
  | v => trivial
  | lam _ b => exact b h _
  | ap _ _ f a => exact ⟨renHead h.1 _, f h.2.1 _, a h.2.2 _⟩

theorem liftN {s : Env} {n} (h : ∀ i, i < n → Neutral (s i)) :
    ∀ i, i < n+1 → Neutral (ext s i) := by
  intro i hi
  cases i with
  | zero => simp [ext,Neutral,Head]
  | succ i =>
    have g := h i (by omega)
    exact ⟨renHead g.1 _,renNormal g.2 _⟩

theorem subHead {t n} {s : Env} (h : Head t) (g : Scope n t)
    (e : ∀ i, i < n → Neutral (s i)) : Head (sub s t) := by
  cases t with
  | v i => exact (e i g).1
  | lam => exact (h _ rfl).elim
  | ap => simp [Head]

theorem subNormal {t n} {s : Env} (h : Normal t) (g : Scope n t)
    (e : ∀ i, i < n → Neutral (s i)) : Normal (sub s t) := by
  induction t generalizing n s with
  | v i => exact (e i g).2
  | lam _ b => exact b h g (liftN e)
  | ap _ _ f a => exact ⟨subHead h.1 g.1 e,f h.2.1 g.1 e,a h.2.2 g.2 e⟩

def tapped (c : Env) : Env := fun i => ap (v 0) (c i)
def normalized (c : Env) (p : T) := lam (sub (tapped c) p)

theorem normalize {m p c} (hp : Input m p) (hc : Markers m c) :
    code m c (wrap m p) ≈β normalized c p ∧ Deed (normalized c p) := by
  have h : Closed (wrap m p) := (scopeWrap ..).mpr hp.1
  have e : ∀ i, i < m → Neutral (tapped c i) := by
    intro i hi
    simp [Neutral,Head,tapped,hc.nf i hi]
  constructor
  · unfold code normalized
    rw [fixedRen h]
    apply Conv.abs
    have j := feedEq (Conv.refl (wrap m p)) (n:=m)
      (a:=fun i => ap (v 0) (ren Nat.succ (c i))) (b:=tapped c)
      (fun i hi => by rw [fixedRen (hc.closed i hi)]; exact .refl _)
    rw [← agree hp.1 (s:=fill m (tapped c) v) (q:=tapped c) (fun _ hi => slot hi _ _)]
    exact j.trans (full ..)
  · refine ⟨?_,_,rfl,subHead hp.2.1 hp.1 e,subNormal hp.2.2 hp.1 e⟩
    apply scopeSub hp.1
    intro i hi
    have g := hc.closed i hi
    refine ⟨Nat.zero_lt_succ _, ?_⟩
    simpa [fixedRen g] using (scopeRen (r:=id) g (m:=1) (by intros; omega))



/-- At binder depth d the fresh head is d. No variable is sent to that
bare head. Every image is a variable or has exactly that head and one arg. -/
structure Safe (n d : Nat) (s : Env) : Prop where
  inj : ∀ i j, i < n → j < n → s i = s j → i = j
  shape : ∀ i, i < n → (∃ j, j ≠ d ∧ s i = v j) ∨ ∃ a, s i = ap (v d) a

theorem Safe.more {n d s} (h : Safe n d s) : Safe (n+1) (d+1) (ext s) := by
  have nz : ∀ i, v 0 ≠ ren Nat.succ (s i) := by intro i; cases s i <;> simp
  constructor
  · intro i j a b e
    cases i <;> cases j
    · rfl
    · exact (nz _ e).elim
    · exact (nz _ e.symm).elim
    · have g := congrArg (sub (one (v 0))) e
      simp [ext,subRen,one] at g
      exact congrArg Nat.succ (h.inj _ _ (by omega) (by omega) g)
  · intro i a
    cases i with
    | zero => exact .inl ⟨0,by omega,rfl⟩
    | succ i =>
      rcases h.shape i (by omega) with ⟨j,b,e⟩|⟨t,e⟩
      · exact .inl ⟨j+1,by omega,by simp [ext,e]⟩
      · exact .inr ⟨ren Nat.succ t,by simp [ext,e]⟩

theorem atom {n d s i t} (h : Safe n d s) (hi : i < n) (ht : Scope n t)
    (e : s i = sub s t) : v i = t := by
  cases t with
  | v => exact congrArg v (h.inj _ _ hi ht e)
  | lam => rcases h.shape i hi with ⟨_,_,g⟩|⟨_,g⟩ <;> rw [g] at e <;> contradiction
  | ap f a =>
    rcases h.shape i hi with ⟨_,_,g⟩|⟨_,g⟩
    · rw [g] at e; contradiction
    rw [g] at e
    have u := (ap.inj e).1
    cases f with
    | ap | lam => contradiction
    | v j =>
      rcases h.shape j ht.1 with ⟨k,b,r⟩|⟨_,r⟩
      · exact (b (v.inj (r.symm.trans u.symm))).elim
      · exact (by have := r.symm.trans u.symm; contradiction)

theorem faithful {n d s p q} (h : Safe n d s) (a : Scope n p) (b : Scope n q)
    (e : sub s p = sub s q) : p = q := by
  induction p generalizing n d s q with
  | v => exact atom h a b e
  | lam _ ih =>
    cases q with
    | v => exact (atom h b a e.symm).symm
    | ap => contradiction
    | lam => exact congrArg lam (ih h.more a b (lam.inj e))
  | ap _ _ i j =>
    cases q with
    | v => exact (atom h b a e.symm).symm
    | lam => contradiction
    | ap => rw [i h a.1 b.1 (ap.inj e).1, j h a.2 b.2 (ap.inj e).2]

theorem injective {m p q c} (hp : Input m p) (hq : Input m q) (hc : Markers m c)
    (h : code m c (wrap m p) ≈β code m c (wrap m q)) : p = q := by
  have hsafe : Safe m 0 (tapped c) :=
    ⟨fun i j a b e => hc.distinct i j a b (ap.inj e).2,fun i _ => .inr ⟨_,rfl⟩⟩
  have nf {t} (h : Deed t) : Normal t := by
    obtain ⟨_,_,rfl,_,j⟩ := h
    exact j
  obtain ⟨ep,dp⟩ := normalize hp hc
  obtain ⟨eq,dq⟩ := normalize hq hc
  exact faithful hsafe hp.1 hq.1 (lam.inj (uniqueNF (p:=normalized c p) (q:=normalized c q)
    (nf dp) (nf dq) (ep.symm.trans (h.trans eq))))

theorem taggedStill {p n u k} (np : Normal p) (h : Run n (sub (labels k) p) u) :
    u = sub (labels k) p := by
  obtain ⟨t,j,rfl⟩ := liftRun (labelsTagged k) h
  have e : ∀ {r a b}, Normal a → Run r a b → b = a := by
    intro r a b g l
    induction l with
    | nil => rfl
    | step a _ ih =>
      cases still g a
      exact ih g
  rw [e np j]

end FrontierResearch
