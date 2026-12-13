import FrontierResearch.Limits
/-!
A delayed self application for the Plotkin construction.
The final argument is the function itself. Until that argument arrives
the two paths carrying x and z are guarded by a variable.
-/
namespace FrontierResearch.Trace
open T
local infixl:72 " ⬝ " => T.ap
abbrev wk := ren Nat.succ
def port (i) := markers 3 i

/-- At a full call, f u (f x r n f z) t f. The ports of the state t
provide the payload u, the next auxiliary term r and the next state n. -/
def core (x z u r n t : T) :=
  v 0 ⬝ u ⬝ (v 0 ⬝ x ⬝ r ⬝ n ⬝ v 0 ⬝ z) ⬝ t ⬝ v 0
def pre (x z : T) :=
  core x z (v 1 ⬝ port 2) (v 1 ⬝ port 1) (v 1 ⬝ port 0) (v 1)
def engine := lam (lam (lam (lam (pre (v 3) (v 2)))))
def fire (x z t) := engine ⬝ x ⬝ z ⬝ t ⬝ engine

theorem shut : Closed engine := by
  simp [engine, Closed, pre, core, port, markers]
theorem normal : Normal engine := by
  simp [engine, pre, core, port, markers, Head]

theorem unfoldFire (x z t) : fire x z t ≈β
    fire (t ⬝ port 2) (fire x (t ⬝ port 1) (t ⬝ port 0) ⬝ z) t := by
  let a := push engine (push t (push z (one x)))
  have j := full 4 (pre (v 3) (v 2)) a
  simp only [feed,fill,pre,core,port,markers,wrap,sub,ext,one,push,a] at j
  exact j

theorem unren {p r q} (h : Par (ren r p) q) : ∃ u, Par p u ∧ q = ren r u := by
  induction p generalizing r q with
  | v => cases h; exact ⟨_,.var _,rfl⟩
  | lam b ih =>
    cases h with
    | abs j =>
      obtain ⟨_,a,rfl⟩ := ih j
      exact ⟨_,.abs a,rfl⟩
  | ap p u ip iu =>
    simp only [ren] at h
    generalize e : ren r p = f at h
    cases h with
    | app j g =>
      rw [← e] at j
      obtain ⟨_,a,rfl⟩ := ip j
      obtain ⟨_,b,rfl⟩ := iu g
      exact ⟨_,.app a b,rfl⟩
    | beta j g =>
      cases p with
      | v | ap => contradiction
      | lam =>
        rw [← lam.inj e] at j
        obtain ⟨_,a,w⟩ := ip (.abs j)
        obtain ⟨_,b,rfl⟩ := iu g
        cases a with
        | abs a =>
          rw [lam.inj w,betaRen]
          exact ⟨_,.beta a b,rfl⟩

theorem coreStep {x z u r n t a} (h : Par (core x z u r n t) a) :
    ∃ x' z' u' r' n' t', a = core x' z' u' r' n' t' ∧
      Par x x' ∧ Par z z' ∧ Par u u' ∧ Par r r' ∧ Par n n' ∧ Par t t' := by
  cases h with
  | app h e =>
    cases e
    cases h with
    | app h ht =>
      cases h with
      | app h j =>
        cases h with
        | app h hu =>
          cases h
          cases j with
          | app j hz =>
            cases j with
            | app j d =>
              cases d
              cases j with
              | app j hn =>
                cases j with
                | app j hr =>
                  cases j with
                  | app j hx =>
                    cases j
                    exact ⟨_,_,_,_,_,_,rfl,hx,hz,hu,hr,hn,ht⟩

theorem preStep {x z a} (h : Par (pre x z) a) :
    ∃ x' z', a = pre x' z' ∧ Par x x' ∧ Par z z' := by
  obtain ⟨_,_,_,_,_,_,rfl,hx,hz,hu,hr,hn,ht⟩ := coreStep h
  have e {i b} (h : Par (v 1 ⬝ port i) b) : b = v 1 ⬝ port i :=
    still (by simp [port,markers,Head]) h
  cases ht
  rw [e hu,e hr,e hn]
  exact ⟨_,_,rfl,hx,hz⟩

def stage1 (x z t) :=
  lam (lam (lam (pre (wk (wk (wk x))) (v 2)))) ⬝ z ⬝ t ⬝ engine
def stage2 (x z t) :=
  lam (lam (pre (wk (wk x)) (wk (wk z)))) ⬝ t ⬝ engine
def stage3 (x z u r n t) :=
  lam (core (wk x) (wk z) u r n t) ⬝ engine

/-- The two flags track a distinguished occurrence inside Ω y or in
a trailing argument. A false flag imposes no condition on that slot. -/
def token := loop ⬝ v 0
inductive Flight : Bool → T → Prop where
  | call {i j x z t} (a : i = true → x = token) (b : j = true → Flight true z) :
      Flight (i || j) (fire x z t)
  | oneArg {i j x z t} (a : i = true → x = token) (b : j = true → Flight true z) :
      Flight (i || j) (stage1 x z t)
  | twoArgs {i j x z t} (a : i = true → x = token) (b : j = true → Flight true z) :
      Flight (i || j) (stage2 x z t)
  | threeArgs {i j x z u r n t} (a : i = true → x = token) (b : j = true → Flight true z) :
      Flight (i || j) (stage3 x z u r n t)
  | extra {i j p z} (a : Flight i p) (b : j = true → Flight true z) :
      Flight (i || j) (p ⬝ z)

theorem Flight.head {i p} (h : Flight i p) : Head p := by cases h <;> intro _ e <;> contradiction

theorem keep {x y} {i : Bool} (h : i = true → x = token) (r : Par x y) :
    i = true → y = token := by
  intro e
  rw [h e] at r
  cases r with
  | app a b => cases b; rw [loopStill a]; rfl



theorem dropWk (a p) : sub (one a) (wk p) = p := by
  simp [wk,subRen,one]

theorem throughWk (s p) : sub (ext s) (wk p) = wk (sub s p) := by
  simp [wk,subRen,renSub,ext]

theorem trail {i j : Bool} {x z r n} (a : i = true → x = token)
    (b : j = true → Flight true z) (h : (i || j) = true) : Flight true (fire x r n ⬝ z) := by
  rw [← h]
  have k : Flight i (fire x r n) := by
    simpa using Flight.call (z:=r) (t:=n) (j:=false) a (by simp)
  exact .extra k b

theorem Flight.step {k p q} (h : Flight k p) (step : Par p q) : Flight k q := by
  induction h generalizing q with
  | @call i j x z t a b ih =>
    cases step with
    | app f e =>
      rw [still normal e]
      cases f with
      | app g _ =>
        cases g with
        | app l hz =>
          cases l with
          | app k hx =>
            rw [still normal k]
            exact .call (keep a hx) (fun h => ih h hz)
          | beta k hx =>
            rw [still (p:=lam (lam (lam (pre (v 3) (v 2))))) normal k]
            exact .oneArg (keep a hx) (fun h => ih h hz)
  | @oneArg i j x z t a b ih =>
    cases step with
    | app f e =>
      rw [still normal e]
      cases f with
      | app g _ =>
        cases g with
        | app l hz =>
          cases l with
          | abs l => cases l with
            | abs l => cases l with
              | abs l =>
                obtain ⟨_,_,rfl,hx,h⟩ := preStep l
                cases h
                obtain ⟨_,u,rfl⟩ := unren hx
                obtain ⟨_,w,rfl⟩ := unren u
                obtain ⟨_,c,rfl⟩ := unren w
                exact .oneArg (keep a c) (fun h => ih h hz)
        | beta l hz =>
          cases l with
          | abs l => cases l with
            | abs l =>
              obtain ⟨_,_,rfl,hx,h⟩ := preStep l
              cases h
              obtain ⟨_,u,rfl⟩ := unren hx
              obtain ⟨_,w,rfl⟩ := unren u
              obtain ⟨x',c,rfl⟩ := unren w
              have eq (q) : sub (one q) (lam (lam (pre (wk (wk (wk x'))) (v 2)))) =
                  lam (lam (pre (wk (wk x')) (wk (wk q)))) := by
                simp only [pre,core,sub,throughWk,dropWk]
                rfl
              rw [eq]
              exact .twoArgs (keep a c) (fun h => ih h hz)
  | @twoArgs i j x z t a b ih =>
    cases step with
    | app f e =>
      rw [still normal e]
      cases f with
      | app l _ =>
        cases l with
        | abs l => cases l with
          | abs l =>
            obtain ⟨_,_,rfl,hx,hz⟩ := preStep l
            obtain ⟨_,u,rfl⟩ := unren hx
            obtain ⟨_,c,rfl⟩ := unren u
            obtain ⟨_,w,rfl⟩ := unren hz
            obtain ⟨_,d,rfl⟩ := unren w
            exact .twoArgs (keep a c) (fun h => ih h d)
      | beta l _ =>
        cases l with
        | abs l =>
          obtain ⟨_,_,rfl,hx,hz⟩ := preStep l
          obtain ⟨_,u,rfl⟩ := unren hx
          obtain ⟨_,c,rfl⟩ := unren u
          obtain ⟨_,w,rfl⟩ := unren hz
          obtain ⟨_,d,rfl⟩ := unren w
          simp only [pre,core,sub,throughWk,dropWk]
          exact .threeArgs (keep a c) (fun h => ih h d)
  | @threeArgs i j x z u r n t a b ih =>
    cases step with
    | app l e =>
      rw [still normal e]
      cases l with
      | abs l =>
        obtain ⟨_,_,_,_,_,_,rfl,hx,hz,_⟩ := coreStep l
        obtain ⟨_,c,rfl⟩ := unren hx
        obtain ⟨_,d,rfl⟩ := unren hz
        exact .threeArgs (keep a c) (fun h => ih h d)
    | beta l e =>
      rw [still normal e]
      obtain ⟨_,_,_,_,_,_,rfl,hx,hz,_⟩ := coreStep l
      obtain ⟨_,c,rfl⟩ := unren hx
      obtain ⟨_,d,rfl⟩ := unren hz
      simp only [core,sub,dropWk,one]
      refine Flight.call (i:=false) (j:=i || j) (by simp) ?_
      intro h
      exact trail (keep a c) (fun h => ih h d) h
  | extra a b ia ib =>
    cases step with
    | app f z => exact .extra (ia f) (fun h => ib h z)
    | beta => exact (a.head _ rfl).elim



/-- A free occurrence in immediate argument position, at binder depth d. -/
@[simp] def Hit (d : Nat) : T → Prop
  | v _ => False
  | ap f a => a = v d ∨ Hit d f ∨ Hit d a
  | lam p => Hit (d+1) p

theorem hitRen {p d} (h : Hit d p) (r) : Hit (r d) (ren r p) := by
  induction p generalizing d r with
  | v => contradiction
  | lam p ih => exact ih (d:=d+1) h (up r)
  | ap f a i j =>
    rcases h with rfl|l|l
    · exact .inl rfl
    · exact .inr (.inl (i l _))
    · exact .inr (.inr (j l _))

theorem rise {p d} (h : Hit d p) : Hit (d+1) (wk p) := hitRen h Nat.succ

theorem coreHit {x z d u r n t} (h : Hit d x ∨ Hit d z) :
    Hit d (core x z u r n t) := by
  simp only [core,Hit]
  rcases h with a|b <;> simp [*]

theorem Flight.hit {k p} (j : Flight k p) (e : k = true) : Hit 0 p := by
  have base : Hit 0 token := .inl rfl
  induction j with
  | call a _ ih =>
    rcases Bool.or_eq_true_iff.mp e with l|r
    · simp [fire,a l,base]
    · simp [fire,ih r rfl]
  | oneArg a _ ih =>
    rcases Bool.or_eq_true_iff.mp e with l|r
    · rw [a l]
      have u := rise (rise (rise base))
      simp [stage1,pre,core,u]
    · simp [stage1,ih r rfl]
  | twoArgs a _ ih =>
    refine .inr (.inl (.inr (.inl (coreHit ?_))))
    rcases Bool.or_eq_true_iff.mp e with l|r
    · exact .inl (rise (rise (by rw [a l]; exact base)))
    · exact .inr (rise (rise (ih r rfl)))
  | threeArgs a _ ih =>
    refine .inr (.inl (coreHit ?_))
    rcases Bool.or_eq_true_iff.mp e with l|r
    · exact .inl (rise (by rw [a l]; exact base))
    · exact .inr (rise (ih r rfl))
  | extra _ _ i j =>
    rcases Bool.or_eq_true_iff.mp e with l|r
    · exact .inr (.inl (i l))
    · exact .inr (.inr (j r rfl))

def shield (d : Nat) := loop ⬝ lam (v (d+1) ⬝ v 0)

inductive Protected : Nat → T → Prop where
  | var : i ≠ d → Protected d (v i)
  | pair : Protected d f → Protected d a → Protected d (ap f a)
  | abs : Protected (d+1) b → Protected d (lam b)
  | hide : Protected d (shield d)

theorem Protected.miss {d t} (g : Protected d t) : ¬ Hit d t := by
  induction g with
  | var => simp
  | pair _ a i j =>
    have h : ∀ k, Protected k (v k) → False := by
      intro k l
      cases l with
      | var b => exact b rfl
    simp only [Hit,i,j,or_false]
    intro e
    cases e
    exact h _ a
  | abs _ ih => exact ih
  | hide => simp [shield,loop,delta]

theorem Protected.rename {p d e} {r : Nat → Nat} (g : Protected d p)
    (h : r d = e) (j : ∀ i, i ≠ d → r i ≠ e) : Protected e (ren r p) := by
  induction g generalizing e r with
  | var a => exact .var (j _ a)
  | pair _ _ i k => exact .pair (i h j) (k h j)
  | abs _ i =>
    apply Protected.abs
    apply i (r:=up r) (e:=e+1) (congrArg Nat.succ h)
    intro l b
    cases l with
    | zero => simp [up]
    | succ l => exact fun w => j l (by omega) (Nat.succ.inj w)
  | hide =>
    have a : Closed loop := by simp [Closed,loop,delta]
    simp only [shield,ren,fixedRen a,up,h]
    exact .hide

theorem Protected.inst {p d e} {s : Env} (g : Protected d p)
    (h : s d = v e) (j : ∀ i, i ≠ d → Protected e (s i)) : Protected e (sub s p) := by
  induction g generalizing e s with
  | var a => exact j _ a
  | pair _ _ i k => exact .pair (i h j) (k h j)
  | abs _ i =>
    apply Protected.abs
    apply i (by simp [ext,h])
    intro l b
    cases l with
    | zero => exact .var (by omega)
    | succ l => exact (j l (by omega)).rename rfl (by intros; omega)
  | hide =>
    have a : Closed loop := by simp [Closed,loop,delta]
    simp only [shield,sub,fixed a,ext,h,ren]
    exact .hide

theorem Protected.step {p q d} (g : Protected d p) (j : Par p q) : Protected d q := by
  induction j generalizing d with
  | var => exact g
  | abs _ i => cases g with | abs a => exact .abs (i a)
  | app a b i k =>
    cases g with
    | pair l r => exact .pair (i l) (k r)
    | hide =>
      have n : Normal (lam (ap (v (d+1)) (v 0))) := by simp [Head]
      rw [loopStill a,still n b]
      exact .hide
  | beta _ _ i k =>
    cases g with
    | pair l r =>
      cases l with
      | abs a =>
        apply (i a).inst (s:=one _) (e:=d) rfl
        intro index h
        cases index with
        | zero => exact k r
        | succ index => exact .var (by omega)

theorem closedSafe {p n} (h : Scope n p) : Protected n p := by
  induction p generalizing n with
  | v => exact .var (Nat.ne_of_lt h)
  | ap _ _ f a => exact .pair (f h.1) (a h.2)
  | lam _ b => exact .abs (b h)

theorem separate {z t} (a : Closed z) (b : Closed t) :
    ¬ fire token z t ≈β fire (shield 0) z t := by
  have i : Flight true (fire token z t) :=
    Flight.call (i:=true) (j:=false) (by simp) (by simp)
  have j : Protected 0 (fire (shield 0) z t) :=
    .pair (.pair (.pair (.pair (closedSafe shut) .hide) (closedSafe a)) (closedSafe b)) (closedSafe shut)
  rintro ⟨_,_,_,f,g⟩
  have left : ∀ {n p q}, Run n p q → Flight true p → Flight true q := by
    intro n p q r l
    induction r with
    | nil => exact l
    | step r _ ih => exact ih (l.step r)
  have right : ∀ {n p q}, Run n p q → Protected 0 p → Protected 0 q := by
    intro n p q r l
    induction r with
    | nil => exact l
    | step r _ ih => exact ih (l.step r)
  exact (right g j).miss ((left f i).hit rfl)

end FrontierResearch.Trace
