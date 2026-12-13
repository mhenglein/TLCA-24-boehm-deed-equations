import FrontierResearch.Boundary
import FrontierResearch.Arities
import FrontierResearch.Inverse

/-! A finite list of probes at I needs a changed first entry and a
second entry of infinite order. Reduction is unrestricted throughout. -/
namespace FrontierResearch.Probe
open T Rows Diagram Plotkin Universal
local infixl:72 " ⬝ " => T.ap

def stack (p : T) (xs : List T) := xs.foldl ap p

theorem stackMap (s p xs) :
    sub s (stack p xs) = stack (sub s p) (xs.map (sub s)) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => exact ih (p ⬝ x)

theorem stackCongr {p q} (e : p ≈β q) (xs) : stack p xs ≈β stack q xs := by
  induction xs generalizing p q with
  | nil => exact e
  | cons _ _ ih => exact ih (e.app (.refl _))

theorem stackRigid {p} (e : Rigid p) (xs) : Rigid (stack p xs) := by
  induction xs generalizing p with
  | nil => exact e
  | cons _ _ ih => exact ih (rigidApp e _)

theorem stackJoin (p xs ys) : stack p (xs ++ ys) = stack (stack p xs) ys :=
  List.foldl_append

/-- Only a head outside the d local binders can hide arbitrary syntax. -/
inductive Mask : Nat → T → T → Prop
  | hide {d i u xs} : d ≤ i → Mask d (stack (v i) xs) u
  | var {d i} : Mask d (v i) (v i)
  | app : Mask d f g → Mask d x y → Mask d (ap f x) (ap g y)
  | abs {d p q} : Mask (d+1) p q → Mask d (lam p) (lam q)

theorem Mask.rename {d p q} (h : Mask d p q) {e} {r : Nat → Nat}
    (g : ∀ i, d ≤ i → e ≤ r i) : Mask e (ren r p) (ren r q) := by
  induction h generalizing e r with
  | @hide d i u xs hi =>
      have a (x) : ren r (stack x xs) = stack (ren r x) (xs.map (ren r)) := by
        induction xs generalizing x with
        | nil => rfl
        | cons y ys ih => exact ih (x ⬝ y)
      rw [a]
      exact .hide (g i hi)
  | var => exact .var
  | app _ _ f a => exact .app (f g) (a g)
  | abs _ j =>
    apply Mask.abs
    apply j
    intro i hi
    cases i with
    | zero => omega
    | succ i => exact Nat.succ_le_succ (g i (by omega))

theorem Mask.inst {d p q} (h : Mask d p q) {e s t}
    (keep : ∀ i, d ≤ i → ∃ j, e ≤ j ∧ s i = v j)
    (ok : ∀ i, Mask e (s i) (t i)) : Mask e (sub s p) (sub t q) := by
  induction h generalizing e s t with
  | @hide d i u xs hi =>
    obtain ⟨j,hj,l⟩ := keep i hi
    rw [stackMap,sub,l]
    exact .hide hj
  | var => exact ok _
  | app _ _ f a => exact .app (f keep ok) (a keep ok)
  | abs _ ih =>
    apply Mask.abs
    apply ih
    · intro i hi
      cases i with
      | zero => omega
      | succ i =>
        obtain ⟨j,hj,l⟩ := keep i (by omega)
        exact ⟨j+1,by omega,by simp [ext,l]⟩
    · intro i
      cases i with
      | zero => exact .var
      | succ i => exact (ok i).rename fun _ hi => Nat.succ_le_succ hi

theorem Mask.step {d p q r} (h : Mask d p q) (j : Par q r) :
    ∃ u, Par p u ∧ Mask d u r := by
  induction j generalizing d p with
  | var => exact ⟨_,idle _,h⟩
  | abs _ ih =>
    cases h with
    | hide e => exact ⟨_,idle _,.hide e⟩
    | abs l =>
      obtain ⟨_,a,b⟩ := ih l
      exact ⟨_,.abs a,.abs b⟩
  | app _ _ f a =>
    cases h with
    | hide e => exact ⟨_,idle _,.hide e⟩
    | app l r =>
      obtain ⟨_,u,w⟩ := f l
      obtain ⟨_,i,k⟩ := a r
      exact ⟨_,.app u i,.app w k⟩
  | beta _ _ f a =>
    cases h with
    | hide e => exact ⟨_,idle _,.hide e⟩
    | @app _ _ _ x _ l r =>
      cases l with
      | @hide _ i _ xs e =>
        refine ⟨_,idle _,?_⟩
        simpa only [stackJoin,stack,List.foldl_cons,List.foldl_nil,List.foldl_append]
          using (Mask.hide (xs:=xs ++ [x]) (u:=_) e)
      | abs v =>
        obtain ⟨_,u,w⟩ := f v
        obtain ⟨_,i,k⟩ := a r
        refine ⟨_,.beta u i,w.inst ?_ ?_⟩
        · intro z hz
          cases z with
          | zero => omega
          | succ z => exact ⟨z,by omega,rfl⟩
        · intro z
          cases z with
          | zero => exact k
          | succ => exact .var

theorem Mask.path {n d p q r} (h : Mask d p q) (j : Run n q r) :
    ∃ u, p ≈β u ∧ Mask d u r := by
  induction j generalizing p with
  | nil => exact ⟨_,.refl _,h⟩
  | step a _ ih =>
    obtain ⟨_,e,i⟩ := h.step a
    obtain ⟨_,b,l⟩ := ih i
    exact ⟨_,e.conv.trans b,l⟩

theorem changes {p} (r : Rigid p) {s : Env} (h : ¬ Rigid (sub s p)) :
    ∃ i xs, p ≈β stack (v i) xs := by
  have mask {d t u} (e : ∀ i, i < d → u i = v i) : Mask d t (sub u t) := by
    induction t generalizing d u with
    | v i =>
      by_cases l : i < d
      · rw [sub,e i l]; exact .var
      · exact .hide (xs:=[]) (Nat.le_of_not_gt l)
    | ap _ _ f a => exact .app (f e) (a e)
    | lam _ f =>
      apply Mask.abs
      apply f
      intro i hi
      cases i with
      | zero => rfl
      | succ i => simp [ext,e i (by omega)]
  apply Classical.byContradiction
  intro no
  apply h
  rintro b ⟨_,_,_,l,j⟩
  obtain ⟨_,rfl,_⟩ := peelLam j
  obtain ⟨_,eq,g⟩ := (mask (d:=0) (u:=s) (t:=p) (by intros; omega)).path l
  cases g with
  | hide => exact no ⟨_,_,eq⟩
  | abs => exact r _ eq

/-- Infinite order is a property of the beta class. -/
def InfiniteOrder (t : T) := ∀ d, ∃ p, t ≈β wrap d p

theorem stripFinite {t} (h : ¬ InfiniteOrder t) :
    ∃ d p, t ≈β wrap d p ∧ Rigid p := by
  have max (n : Nat) (hn : ¬ ∃ p, t ≈β wrap n p) :
      ∃ d p, t ≈β wrap d p ∧ Rigid p := by
    induction n with
    | zero => exact (hn ⟨t,.refl _⟩).elim
    | succ n ih =>
      by_cases g : ∃ p, t ≈β wrap n p
      · obtain ⟨p,e⟩ := g
        refine ⟨n,p,e,fun b j => hn ⟨b,e.trans ?_⟩⟩
        have a : wrap n (lam b) = wrap (n+1) b := by
          clear e j hn ih
          induction n with
          | zero => rfl
          | succ n l => exact congrArg lam l
        rw [← a]
        exact (wrap_iff ..).mpr j
      · exact ih g
  obtain ⟨n,g⟩ := Classical.not_forall.mp h
  exact max n g

theorem transport {p q} (e : p ≈β q) (r : Rigid q) : Rigid p :=
  fun _ j => r _ (e.symm.trans j)

def guard (k : Nat) := wrap (2*k) delta
def padding (k : Nat) := List.replicate k (guard k) ++ List.replicate (2*k+1) delta

theorem copies (t a : T) (n) :
    stack t (List.replicate n a) = feed n t (fun _ => a) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; exact ih _

theorem consume {n : Nat} (xs : List T) (h : xs.length ≤ n) :
    stack (wrap n delta) xs ≈β wrap (n-xs.length) delta := by
  have shut (d) : Closed (wrap d delta) := by
    induction d with
    | zero => simp [delta,Closed]
    | succ d ih => exact bigger ih 1
  induction xs generalizing n with
  | nil => exact .refl _
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have eat : wrap (n+1) delta ⬝ x ≈β wrap n delta := by
        apply Conv.trans (Par.beta (idle _) (idle _)).conv
        rw [fixed (shut n)]; exact .refl _
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact (stackCongr eat xs).trans (ih (by simpa using h))

theorem trigger {k} (xs : List T) (h : xs.length ≤ 2*k) :
    Rigid (stack (stack (guard k) xs) (List.replicate (2*k+1) delta)) := by
  let n := 2*k-xs.length
  have e : stack (guard k) xs ≈β wrap n delta := consume xs h
  have a : 2*k+1 = n + (1+xs.length) := by unfold n; omega
  rw [a,← List.replicate_append_replicate,stackJoin]
  have f := (stackCongr e (List.replicate n delta)).trans
    (consume (n:=n) _ (by simp))
  rw [List.length_replicate,Nat.sub_self,wrap] at f
  apply transport (stackCongr f _)
  rw [Nat.add_comm 1 xs.length,List.replicate_succ]
  exact stackRigid rigidLoop _

theorem afterStack {p} (r : Rigid p) (d : Nat) :
    ∃ b, ∀ k, b ≤ k → Rigid (stack (wrap d p) (padding k)) := by
  have reduce (k : Nat) (h : d ≤ k) :
      stack (wrap d p) (padding k) ≈β
        stack (stack (sub (fill d (fun _ => guard k) v) p)
          (List.replicate (k-d) (guard k))) (List.replicate (2*k+1) delta) := by
    have a : List.replicate k (guard k) =
        List.replicate d (guard k) ++ List.replicate (k-d) (guard k) := by
      rw [List.replicate_append_replicate, Nat.add_sub_of_le h]
    rw [padding,a,stackJoin,stackJoin,copies (wrap d p) (guard k) d]
    exact stackCongr (stackCongr (full ..) _) _
  by_cases e : ∀ s, Rigid (sub s p)
  · exact ⟨d,fun k h => transport (reduce k h) (stackRigid (stackRigid (e _) _) _)⟩
  obtain ⟨_,j⟩ := Classical.not_forall.mp e
  obtain ⟨i,xs,l⟩ := changes r j
  refine ⟨d + xs.length,fun k hk => transport (reduce k (by omega)) ?_⟩
  apply transport (stackCongr (stackCongr (l.inst _) _) _)
  rw [stackMap,sub]
  by_cases g : i < d
  · rw [slot g,← stackJoin (guard k)]
    apply trigger
    simp only [List.length_append,List.length_map,List.length_replicate]
    omega
  · have eq := fillAbove d (i-d) (fun _ => guard k) v
    rw [Nat.sub_add_cancel (by omega)] at eq
    rw [eq]
    exact stackRigid (stackRigid (stackRigid (rigidVar _) _) _) _

theorem hit {t} (h : ¬ InfiniteOrder t) :
    ∃ b, ∀ k, b ≤ k → Rigid (stack t (padding k)) := by
  obtain ⟨d,p,e,r⟩ := stripFinite h
  obtain ⟨b,g⟩ := afterStack r d
  exact ⟨b,fun k h => transport (stackCongr e _) (g k h)⟩

theorem cannotHit {t} (a : InfiniteOrder t) (xs) : ¬ Rigid (stack t xs) := by
  induction xs generalizing t with
  | nil =>
    obtain ⟨_,e⟩ := a 1
    exact fun r => r _ e
  | cons x xs ih =>
    apply ih
    intro d
    obtain ⟨p,e⟩ := a (d+1)
    refine ⟨sub (under d (one x)) p,(e.app (.refl x)).trans ?_⟩
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [subWrap]; exact .refl _

theorem infiniteIff (t) : InfiniteOrder t ↔ ∀ xs, ¬ Rigid (stack t xs) := by
  refine ⟨cannotHit,fun u => Classical.byContradiction fun h => ?_⟩
  obtain ⟨k,e⟩ := hit h
  exact u _ (e k (Nat.le_refl _))

/-- The absorbing case is included even though it has infinite order. -/
def Absorbs (t : T) := ∀ x, t ⬝ x ≈β t

theorem absorbed {t} (h : Absorbs t) (xs) : stack t xs ≈β t := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (stackCongr (h x) xs).trans ih

theorem exampleAbsorbs : ∃ t, Closed t ∧ InfiniteOrder t ∧ Absorbs t := by
  let t := Arities.selfLambda ⬝ Arities.selfLambda
  have cl : Closed t := ⟨Arities.selfLambdaClosed,Arities.selfLambdaClosed⟩
  have step : t ≈β lam t := Arities.selfApplication
  refine ⟨t,cl,?_,fun x => (step.app (.refl x)).trans ?_⟩
  · intro d
    refine ⟨t,?_⟩
    induction d with
    | zero => exact .refl _
    | succ _ ih => exact step.trans ih.abs
  · apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed cl]; exact .refl _

def Safe (t : T) := Closed t ∧ Normal t ∧ EtaFree t

theorem safePadding {k t} (h : t ∈ padding k) : Safe t := by
  have all (d) : Safe (wrap d delta) := by
    induction d with
    | zero =>
      simp [Safe,Closed,delta,Head]
      intro f; cases f <;> simp
    | succ d ih =>
      refine ⟨bigger ih.1 1,ih.2.1,ih.2.2,?_⟩
      cases d <;> simp [delta]
  rcases List.mem_append.mp h with l|l
  · rw [(List.mem_replicate.mp l).2]; exact all _
  · rw [(List.mem_replicate.mp l).2]; exact all 0

theorem cleanStack {m t} (h : CleanBody m t) (xs : List T)
    (g : ∀ z ∈ xs, Safe z) : CleanBody m (stack t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := g x (by simp)
    exact ih (t:=t ⬝ x) ⟨⟨⟨h.1.1,bigger a _⟩,by simp [Head],
      h.1.2.1,h.1.2.2,b⟩,h.2,c⟩ (fun z hz => g z (by simp [hz]))

theorem fixedStack (s k t) :
    sub s (stack t (padding k)) = stack (sub s t) (padding k) := by
  rw [stackMap]
  have e : (padding k).map (sub s) = padding k :=
    by
      rw [← List.map_id (padding k)]
      simp only [List.map_map,Function.comp_id]
      exact List.map_congr_left fun _ h => fixed (safePadding h).1 _
  rw [e]

theorem cleanFreeze (i t) : etaCount (freeze i t) = 0 := by
  unfold freeze
  induction t generalizing i with
  | v => rfl
  | ap _ _ f g => simp only [compile,etaCount,f,g]
  | lam t ih =>
    simp only [compile,etaCount,show Trace.wk (v i) = v (i+1) from rfl,ih]
    cases t <;> rfl

def exercise (n t) := v (n+1) ⬝ freeze (n+1) t
def field (n k a t) := stack (v n) (padding k) ⬝ a ⬝ exercise n t

theorem valid {n a t} (k) (ga : Scope (n+2) a ∧ Normal a ∧ EtaFree a)
    (gt : Scope (n+2) t) : CleanInput (n+2) (field n k a t) := by
  have l := cleanStack (m:=n+2) (t:=v n) (by simp [CleanBody,Input,Neutral,Head])
    (padding k) (fun _ => safePadding)
  obtain ⟨s,u⟩ := frozen (d:=n+1) gt (by omega)
  refine ⟨⟨⟨⟨l.1.1,ga.1⟩,by simp [exercise,s]⟩,by simp [field,Head],?_⟩,?_⟩
  · exact ⟨by simp [Head],⟨l.1.2.1,l.1.2.2,ga.2.1⟩,
      by simp [Head],trivial,u⟩
  · apply (countZero _).mp
    rw [countWrap (t:=field ..) (by rfl)]
    simp [field,exercise,(countZero _).mpr l.2,(countZero _).mpr ga.2.2,cleanFreeze]

theorem exerciseAt {s : Env} {n} (a : s (n+1) ≈β ident) (t) :
    sub s (exercise n t) ≈β sub s t :=
  (a.app (thaw a t)).trans (identity _)

def P (n k h) := field n k (v (n+1)) (h ⬝ v n)
def Q (n k h) := field n k ident (h ⬝ v n)
def R (n k h) := field n k ident (h ⬝ eta (v n))

theorem clean {h} (e : Closed h) (n k) :
    CleanInput (n+2) (P n k h) ∧ CleanInput (n+2) (Q n k h) ∧
    CleanInput (n+2) (R n k h) := by
  have vI : Scope (n+2) ident ∧ Normal ident ∧ EtaFree ident := by simp [ident]
  have f : Scope (n+2) (h ⬝ v n) := ⟨bigger e _,by simp⟩
  exact ⟨valid _ (by simp) f,valid _ vI f,
    valid _ vI ⟨bigger e _,by simp [eta,Trace.wk]⟩⟩

theorem fields {s h n} (e : Closed h) (a : s (n+1) ≈β ident) :
    (sub s (exercise n (h ⬝ v n)) ≈β sub s (exercise n (h ⬝ eta (v n)))) ↔
      h ⬝ s n ≈β h ⬝ eta (s n) := by
  rw [changeSides (exerciseAt a _) (exerciseAt a _),sub,sub,sub,subEta,fixed e]
  rfl

def Easy (n k : Nat) (s : Env) :=
  s (n+1) ≈β ident ∨ Rigid (stack (s n) (padding k)) ∨ Absorbs (s n)

theorem bits {s h n k} (e : Closed h)
    (ok : ∀ b, Closed b → h ⬝ b ≈β h ⬝ eta b) (cl : Closed (s n))
    (g : Easy n k s) :
    (sub s (P n k h) ≈β sub s (Q n k h) ↔ sub s (P n k h) ≈β sub s (R n k h)) := by
  simp only [P,Q,R,field,sub,fixedStack,show sub s ident = ident from rfl]
  rcases g with a|r|abs
  · exact iff_of_true (((Conv.refl _).app a).app (.refl _))
      (((Conv.refl _).app a).app ((fields e a).mpr (ok _ cl)))
  · exact ⟨fun j => (Conv.app ((Conv.refl _).app (forces r j))
        ((fields e (forces r j)).mpr (ok _ cl))),
      fun j => ((Conv.refl _).app (forces r j)).app (.refl _)⟩
  · have collapse (x y) : stack (s n) (padding k) ⬝ x ⬝ y ≈β s n :=
      by
        have j := absorbed abs (padding k ++ [x,y])
        rw [stackJoin] at j
        exact j
    exact iff_of_true ((collapse _ _).trans (collapse _ _).symm)
      ((collapse _ _).trans (collapse _ _).symm)

theorem originalRow {n p q x} :
    Solves (wrap (n+1) p) (wrap (n+1) q) x ↔
      sub (row n x) p ≈β sub (row n x) q :=
  (changeSides (residual n p x) (residual n q x)).trans (wrap_iff ..)

theorem originalSets {h} (e : Closed h)
    (bad : ¬ h ⬝ v 0 ≈β h ⬝ eta (v 0)) (n k) {x} (hx : Closed x) :
    (Solves (wrap (n+2) (P n k h)) (wrap (n+2) (Q n k h)) x ↔ x ≈β ident) ∧
    ¬ Solves (wrap (n+2) (P n k h)) (wrap (n+2) (R n k h)) x := by
  let s := row (n+1) x
  have b : s n = v n := tail (by omega) _
  have a : s (n+1) = x := first hx _
  have r : Rigid (stack (s n) (padding k)) := b.symm ▸ stackRigid (rigidVar _) _
  rw [originalRow,originalRow]
  change (sub s _ ≈β sub s _ ↔ x ≈β ident) ∧ ¬ sub s _ ≈β sub s _
  simp only [P,Q,R,field,sub,fixedStack,show sub s ident = ident from rfl]
  constructor
  · exact ⟨fun z => a ▸ forces r z,fun g => ((Conv.refl _).app
      (show s (n+1) ≈β ident from a.symm ▸ g)).app (.refl _)⟩
  · intro z
    have j := (cancel (rigidApp r _) (rigidApp r _) z).2
    have t := ((fields e (forces r z)).mp j).inst (fun _ => v 0)
    rw [sub,sub,subEta,b,sub,fixed e] at t
    exact bad t

/-- Either the controller stays at I, or the second reading has one of
the two behaviours handled by the argument. -/
def Limited (a b : T) := a ≈β ident ∨ ¬ InfiniteOrder b ∨ Absorbs b

theorem collision {n c} (hc : Markers (n+2) c) (ss : List T)
    (cl : ∀ s ∈ ss, Closed s)
    (lim : ∀ s ∈ ss, Limited (s ⬝ c (n+1)) (s ⬝ c n)) :
    ∃ p q r, CleanInput (n+2) p ∧ CleanInput (n+2) q ∧ CleanInput (n+2) r ∧
      (∀ s ∈ ss, Solves (normalized c p) (normalized c q) s ↔
        Solves (normalized c p) (normalized c r) s) ∧
      ∀ x, Closed x →
        (Solves (wrap (n+2) p) (wrap (n+2) q) x ↔ x ≈β ident) ∧
        ¬ Solves (wrap (n+2) p) (wrap (n+2) r) x := by
  have each (s) (l : s ∈ ss) :
      ∃ b, ∀ k, b ≤ k → Easy n k (fun i => s ⬝ c i) := by
    rcases lim s l with a|f|u
    · exact ⟨0,fun _ _ => .inl a⟩
    · obtain ⟨b,h⟩ := hit f
      exact ⟨b,fun k g => .inr (.inl (h k g))⟩
    · exact ⟨0,fun _ _ => .inr (.inr u)⟩
  obtain ⟨k,j⟩ := common (F:=fun s k => Easy n k (fun i => s ⬝ c i)) ss each
  obtain ⟨_,_,_,hs,hn,hb,all⟩ := Programs.enumeration
  obtain ⟨h,hh,ok,bad⟩ := witness hs hn hb all
  obtain ⟨u,v,w⟩ := clean hh n k
  refine ⟨_,_,_,u,v,w,?_,fun _ hx => originalSets hh bad n k hx⟩
  intro s m
  rw [deedRow u.1 v.1 hc,deedRow u.1 w.1 hc]
  exact bits hh ok ⟨cl s m,hc.closed n (by omega)⟩ (j k (Nat.le_refl _) s m)

/-- Agreement on the list must force the same original bit. This tests
every possible rule on the answer vector, without requiring it computable. -/
def Sufficient (good : T → Prop) (m : Nat) (c : Env) (x : T) (ss : List T) :=
  ∀ p q u w, good p → good q → good u → good w →
    (∀ s ∈ ss, Solves (normalized c p) (normalized c q) s ↔
      Solves (normalized c u) (normalized c w) s) →
    (Solves (wrap m p) (wrap m q) x ↔ Solves (wrap m u) (wrap m w) x)

theorem necessary {n c ss} (hc : Markers (n+2) c) (cl : ∀ s ∈ ss, Closed s)
    (g : Sufficient (CleanInput (n+2)) (n+2) c ident ss) :
    ∃ s ∈ ss, ¬ (s ⬝ c (n+1) ≈β ident) ∧
      InfiniteOrder (s ⬝ c n) ∧ ¬ Absorbs (s ⬝ c n) := by
  apply Classical.byContradiction
  intro no
  have lim (s) (m : s ∈ ss) : Limited (s ⬝ c (n+1)) (s ⬝ c n) := by
    by_cases i : s ⬝ c (n+1) ≈β ident
    · exact .inl i
    by_cases h : InfiniteOrder (s ⬝ c n)
    · exact .inr (.inr (Classical.byContradiction fun f => no ⟨s,m,i,h,f⟩))
    · exact .inr (.inl h)
  obtain ⟨p,q,r,a,b,d,eq,diff⟩ := collision hc ss cl lim
  have f := diff ident (by simp [Closed,ident])
  exact f.2 ((g p q p r a b a d eq).mp (f.1.mpr (.refl _)))

end FrontierResearch.Probe
