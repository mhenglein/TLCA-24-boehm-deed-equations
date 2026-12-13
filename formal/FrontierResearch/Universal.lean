import FrontierResearch.Rows
import FrontierResearch.OneEta

namespace FrontierResearch.Universal
open T Plotkin Rows
local infixl:72 " ⬝ " => T.ap

/-- Free occurrence, relative to the body below the common prefix. -/
@[simp] def Occurs (i : Nat) : T → Prop
  | v j => i = j
  | ap f a => Occurs i f ∨ Occurs i a
  | lam p => Occurs (i+1) p

def Full (m : Nat) (p : T) := Input m p ∧ ∀ i, i < m → Occurs i p

def spine (n : Nat) := feed n (v n) v

theorem spineInput (n) : Input (n+2) (spine n) := by
  have aux {j t} (ht : Input (n+2) t) (hj : j ≤ n) : Input (n+2) (feed j t v) := by
    induction j generalizing t with
    | zero => exact ht
    | succ j ih => exact ih ⟨⟨ht.1,by change j < n+2; omega⟩,by simp [Head],
        ht.2.1,ht.2.2,trivial⟩ (by omega)
  exact aux (by simp [Input,Neutral,Head]) (Nat.le_refl _)

theorem spineUses {i n} (h : i ≤ n) : Occurs i (spine n) := by
  have aux {k t} (j : Occurs i t ∨ i < k) : Occurs i (feed k t v) := by
    induction k generalizing t with
    | zero => exact j.resolve_right (by omega)
    | succ k ih =>
      apply ih
      simp only [Occurs]
      exact j.elim (fun e => .inl (.inl e)) (fun e => by
        by_cases b : i = k
        · exact .inl (.inr b)
        · exact .inr (by omega))
  exact aux (Nat.eq_or_lt_of_le h)

theorem spineRigid {n} {s : Env} (l : Rigid (s n)) : Rigid (sub s (spine n)) := by
  rw [spine,subFeed]
  have aux (k) {t} (h : Rigid t) : Rigid (feed k t s) := by
    induction k generalizing t with
    | zero => exact h
    | succ k ih => exact ih (rigidApp h _)
  exact aux n l

def body (n : Nat) (a f h b : T) :=
  spine n ⬝ a ⬝ call (v (n+1)) f (data (v (n+1))) ⬝ call (v (n+1)) h b

def left (n f h) := body n (v (n+1)) f h (v n)
def right (n g h b) := body n (pack (data (v (n+1)))) g h b

theorem fullBody {n f h a b} (hf : Closed f) (hh : Closed h)
    (ha : Scope (n+2) a) (na : Normal a) (hb : Scope (n+2) b) (nb : Normal b) :
    Full (n+2) (body n a f h b) := by
  have e := spineInput n
  have j := callInput (m:=n+2) (i:=n+1) (x:=data (v (n+1))) (by omega) hf
    (by simp [data,second]) (by simp [data,second,Head])
  have l := callInput (i:=n+1) (by omega) hh hb nb
  refine ⟨⟨⟨⟨⟨e.1,ha⟩,j.1⟩,l.1⟩,by simp [body,Head],by simp [Head],
    ⟨by simp [Head],⟨e.2.1,e.2.2,na⟩,j.2.2⟩,l.2.2⟩,?_⟩
  intro i hi
  by_cases d : i ≤ n
  · exact .inl (.inl (.inl (spineUses d)))
  have eq : i = n+1 := by omega
  exact .inr (.inl (.inl (.inl eq)))

theorem fullInputs {f g h} (hf : Closed f) (hg : Closed g) (hh : Closed h) (n) :
    Full (n+2) (left n f h) ∧ Full (n+2) (right n g h (v n)) ∧
    Full (n+2) (right n g h (eta (v n))) := by
  have a : Scope (n+2) (pack (data (v (n+1)))) := by
    simp [pack,data,pair,Trace.wk,ident,second,up]
  have b : Normal (pack (data (v (n+1)))) := by
    simp [pack,data,pair,Trace.wk,ident,second,Head]
  exact ⟨fullBody hf hh (by simp) trivial (by simp) trivial,
    fullBody hg hh a b (by simp) trivial,
    fullBody hg hh a b (by simp [eta,Trace.wk]) (by simp [eta,Trace.wk,Head])⟩

/-- At a rigid second slot the equation is exactly two independent conditions. -/
theorem atRigid {n f g h} {s : Env} (hf : Closed f) (hg : Closed g) (hh : Closed h)
    (l : Rigid (s n)) (b) :
    sub s (left n f h) ≈β sub s (right n g h b) ↔
      Fits f g (s (n+1)) ∧ h ⬝ s n ≈β h ⬝ sub s b := by
  have r := spineRigid l
  let t := sub s (spine n)
  let a := s (n+1)
  let k := pack (data a)
  let m := fun u => sub s (call (v (n+1)) u (data (v (n+1))))
  let c := fun u => sub s (call (v (n+1)) h u)
  have read {u} (hu : Closed u) (e : a ≈β k) : m u ≈β u ⬝ data a :=
    runCall (s:=s) (a:=v (n+1)) hu e _
  have finalEq (e : a ≈β k) : c (v n) ≈β c b ↔ h ⬝ s n ≈β h ⬝ sub s b :=
    changeSides (runCall (s:=s) (a:=v (n+1)) hh e _) (runCall (s:=s) (a:=v (n+1)) hh e _)
  have pk : sub s (pack (data (v (n+1)))) = k := subPack _ _
  unfold left right body
  simp only [sub,pk]
  change t ⬝ a ⬝ m f ⬝ c (v n) ≈β t ⬝ k ⬝ m g ⬝ c b ↔ _
  constructor
  · intro j
    obtain ⟨d,z⟩ := cancel (rigidApp (rigidApp r a) (m f)) (rigidApp (rigidApp r k) (m g)) j
    obtain ⟨y,w⟩ := cancel (rigidApp r a) (rigidApp r k) d
    have e := (cancel r r y).2
    exact ⟨⟨e,(changeSides (read hf e) (read hg e)).mp w⟩,(finalEq e).mp z⟩
  · rintro ⟨⟨e,j⟩,d⟩
    exact (((Conv.refl t).app e).app ((changeSides (read hf e) (read hg e)).mpr j)).app
      ((finalEq e).mpr d)


/-- All choices of the other slots are allowed, even open ones. -/
theorem sameRow {n f g h} {s : Env} (hf : Closed f) (hg : Closed g) (hh : Closed h)
    (ok : ∀ b, Closed b → h ⬝ b ≈β h ⬝ eta b) (hb : Closed (s n)) :
    sub s (left n f h) ≈β sub s (right n g h (v n)) ↔
    sub s (left n f h) ≈β sub s (right n g h (eta (v n))) := by
  by_cases la : ∃ t, s n ≈β lam t
  · obtain ⟨t,e⟩ := la
    have j := ((etaCongr e).trans (etaLam t)).trans e.symm
    have y : sub s (v n) ≈β sub s (eta (v n)) := by
      rw [subEta]; exact j.symm
    exact changeSides (.refl _) ((Conv.refl _).app ((Conv.refl _).app y))
  · have l : Rigid (s n) := fun _ e => la ⟨_,e⟩
    rw [atRigid hf hg hh l,atRigid hf hg hh l,subEta,sub]
    exact and_congr Iff.rfl (iff_of_true (.refl _) (ok _ hb))

/-- In the original equation the second argument is a fresh variable. -/
theorem original {n f g h} (hf : Closed f) (hg : Closed g) (hh : Closed h)
    (bad : ¬ (h ⬝ v 0 ≈β h ⬝ eta (v 0))) (a) :
    (Solves (wrap (n+2) (left n f h)) (wrap (n+2) (right n g h (v n))) a ↔ Fits f g a) ∧
    ¬ Solves (wrap (n+2) (left n f h)) (wrap (n+2) (right n g h (eta (v n)))) a := by
  let s := row (n+1) a
  have b : s n = v n := tail (by omega) _
  have l : Rigid (s n) := b.symm ▸ rigidVar n
  have read (x) := ((changeSides (residual (n+1) (left n f h) a)
    (residual (n+1) (right n g h x) a)).trans (wrap_iff ..)).trans (atRigid hf hg hh l x)
  constructor
  · exact (read (v n)).trans ((and_iff_left (Conv.refl _)).trans (rowFits hf hg a _))
  · intro j
    have e := ((read (eta (v n))).mp j).2
    rw [subEta,sub,b] at e
    have t := e.inst (fun _ => v 0)
    simp only [sub,subEta,fixed hh] at t
    exact bad t

theorem exactImage {f g a} (ha : Closed a) :
    Fits f g a ↔ ∃ x, Closed x ∧ Solves f g x ∧ a ≈β pack x := by
  refine ⟨fun j => ⟨data a,⟨ha,by simp [second]⟩,j.2,j.1⟩,?_⟩
  rintro ⟨x,_,h,e⟩
  have r := retract e
  exact ⟨e.trans (packCongr r.symm),
    (changeSides ((Conv.refl f).app r) ((Conv.refl g).app r)).mpr h⟩

theorem deedRow {m p q c s} (hp : Input m p) (hq : Input m q) (hc : Markers m c) :
    Solves (normalized c p) (normalized c q) s ↔
      sub (fun i => s ⬝ c i) p ≈β sub (fun i => s ⬝ c i) q :=
  (changeSides ((normalize hp hc).1.app (.refl s)) ((normalize hq hc).1.app (.refl s))).symm.trans
    (encoded hp hq (fun _ _ => .refl _))

theorem countSpine (n) : etaCount (spine n) = 0 := by
  have aux (k t) : etaCount (feed k t v) = etaCount t := by
    induction k generalizing t with
    | zero => rfl
    | succ k ih => simp [ih]
  exact aux n (v n)

theorem single (n f g h) : SingleExpansion (n+2)
    (left n f h) (right n g h (v n)) (right n g h (eta (v n))) := by
  have closedField : etaCount (pack (data (v (n+1)))) = 0 := rfl
  have noRoot (a t b) : rootEta (body n a t h b) = 0 := rfl
  unfold SingleExpansion left right
  rw [countWrap (noRoot ..), countWrap (noRoot ..), countWrap (noRoot ..)]
  simp [body, countSpine, closedField, show etaCount (data (v (n+1))) = 0 from rfl]

/-- For arbitrary closed programs f g the first original set is exactly the
packed solutions of f x = g x. The second is empty, even on open arguments.
The same three full inputs work for all admissible marker lists. -/
theorem universal {f g} (hf : Closed f) (hg : Closed g) (n) :
    ∃ p q r, Full (n+2) p ∧ Full (n+2) q ∧ Full (n+2) r ∧
      SingleExpansion (n+2) p q r ∧
      (∀ c, Markers (n+2) c →
        Deed (normalized c p) ∧ Deed (normalized c q) ∧ Deed (normalized c r) ∧
        ∀ s, Closed s → (Solves (normalized c p) (normalized c q) s ↔
          Solves (normalized c p) (normalized c r) s)) ∧
      (∀ a, (Solves (wrap (n+2) p) (wrap (n+2) q) a ↔ Fits f g a) ∧
        ¬ Solves (wrap (n+2) p) (wrap (n+2) r) a) := by
  obtain ⟨_,_,_,hs,hn,hb,all⟩ := Programs.enumeration
  obtain ⟨h,hh,ok,bad⟩ := witness hs hn hb all
  obtain ⟨a,b,d⟩ := fullInputs hf hg hh n
  refine ⟨_,_,_,a,b,d,single ..,?_,original hf hg hh bad⟩
  intro c hc
  refine ⟨(normalize a.1 hc).2,(normalize b.1 hc).2,(normalize d.1 hc).2,?_⟩
  intro s ht
  exact (deedRow a.1 b.1 hc).trans ((sameRow (n:=n) (s:=fun i => s ⬝ c i)
    hf hg hh ok ⟨ht,hc.closed n (by omega)⟩).trans (deedRow a.1 d.1 hc).symm)

/-- M,N may contain one free variable and any redexes. -/
theorem equation {m k} (hm : Scope 1 m) (hk : Scope 1 k) (n) :
    ∃ p q r, Full (n+2) p ∧ Full (n+2) q ∧ Full (n+2) r ∧
      SingleExpansion (n+2) p q r ∧
      (∀ c, Markers (n+2) c → ∀ s, Closed s →
        (Solves (normalized c p) (normalized c q) s ↔ Solves (normalized c p) (normalized c r) s)) ∧
      (∀ x, Solves (wrap (n+2) p) (wrap (n+2) q) (pack x) ↔
        sub (one x) m ≈β sub (one x) k) ∧
      (∀ a, Closed a → (Solves (wrap (n+2) p) (wrap (n+2) q) a ↔
        ∃ x, Closed x ∧ sub (one x) m ≈β sub (one x) k ∧ a ≈β pack x)) ∧
      (∀ a, ¬ Solves (wrap (n+2) p) (wrap (n+2) r) a) := by
  obtain ⟨p,q,r,hp,hq,hr,singleton,e,j⟩ := universal (f:=lam m) (g:=lam k) hm hk n
  have eq (x) := changeSides (Par.beta (idle m) (idle x)).conv (Par.beta (idle k) (idle x)).conv
  refine ⟨p,q,r,hp,hq,hr,singleton,fun c hc => (e c hc).2.2.2,
    fun x => (j _).1.trans ((packIff ..).trans (eq x)),?_,fun a => (j a).2⟩
  intro a ha
  exact ((j _).1.trans (exactImage ha)).trans
    (exists_congr fun x => and_congr Iff.rfl (and_congr (eq x) Iff.rfl))


/-- The embedding reflects beta equality as well as preserving closedness. -/
theorem packInj (x y) : pack x ≈β pack y ↔ x ≈β y :=
  ⟨fun e => (secondOf ident x).symm.trans (retract e),packCongr⟩

/-- The encoded relation is proper even if the submitted equation is reflexive. -/
theorem rejects {n f g h} (hf : Closed f) (hg : Closed g) (hh : Closed h)
    {c} (hc : Markers (n+2) c) :
    Closed (lam loop) ∧
      ¬ Solves (normalized c (left n f h)) (normalized c (right n g h (v n))) (lam loop) := by
  have hl : Closed loop := by simp [Closed,loop,delta]
  obtain ⟨p,q,_⟩ := fullInputs hf hg hh n
  have j : Reads (n+2) c (lam loop) (fun _ => loop) := by
    intro _ _
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed hl]; exact .refl _
  refine ⟨bigger hl _,fun e => ?_⟩
  have y := (changeSides ((normalize p.1 hc).1.app (.refl _))
    ((normalize q.1 hc).1.app (.refl _))).mpr e
  have z := (encoded p.1 q.1 j).mp y
  exact rigidLoop _ (((atRigid (s:=fun _ => loop) (n:=n) hf hg hh rigidLoop (v n)).mp z).1.1)

/-- This works even with an inconsistent submitted problem. The second slot
ignores its n tail entries and the three fields, returning I. -/
theorem accepts {n f g h} (hf : Closed f) (hg : Closed g) (hh : Closed h)
    {c} (hc : Markers (n+2) c) :
    ∃ t, Closed t ∧ Solves (normalized c (left n f h))
      (normalized c (right n g h (v n))) t := by
  let b := wrap (3+n) ident
  have hi : Closed ident := by simp [Closed,ident]
  have hb : Closed b := (scopeWrap ..).mpr (bigger hi _)
  let s := fun _ : Nat => b
  obtain ⟨p,q,_⟩ := fullInputs hf hg hh n
  have j : Reads (n+2) c (lam b) s := by
    intro _ _
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed hb]; exact .refl _
  refine ⟨lam b,bigger hb _,(changeSides ((normalize p.1 hc).1.app (.refl _))
    ((normalize q.1 hc).1.app (.refl _))).mp ((encoded p.1 q.1 j).mpr ?_)⟩
  have step (k t) (ht : Closed t) (u) : wrap (k+1) t ⬝ u ≈β wrap k t := by
    have hw : Closed (wrap k t) := (scopeWrap ..).mpr (bigger ht _)
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed hw]; exact .refl _
  have discard (k) : feed k (wrap (3+k) ident) s ≈β wrap 3 ident := by
    induction k with
    | zero => exact .refl _
    | succ k ih => exact (feedEq (n:=k) (a:=s) (b:=s) (step (3+k) _ hi (s k))
        (fun _ _ => .refl _)).trans ih
  have sp : sub s (spine n) ≈β wrap 3 ident := by
    rw [spine,subFeed]; exact discard n
  have out (x y z) : sub s (spine n) ⬝ x ⬝ y ⬝ z ≈β ident :=
    (((((sp.app (.refl _)).trans (step 2 _ hi _)).app (.refl _)).trans
      (step 1 _ hi _)).app (.refl _)).trans (step 0 _ hi _)
  exact (out _ _ _).trans (out _ _ _).symm

end FrontierResearch.Universal
