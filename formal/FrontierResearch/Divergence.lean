import FrontierResearch.Residuals

/-! Equal visible orders need not give equal answers, even at order infinity.
Here I is the identity, B⁺ is the one-step eta expansion of B. -/
namespace FrontierResearch.Candidate
open T Rows Probe Plotkin Trace
local infixl:72 " ⬝ " => T.ap

def prepare (u : T) := lam (wk (u ⬝ ident))
def guard (a : T) := lam (wk a ⬝ prepare (v 0))
def portH (h b : T) := lam (v 0 ⬝ DeedProbe.delay h ⬝ v 0 ⬝ wk b)
def reader (j : T) := lam (wk j ⬝ (v 0 ⬝ ident))

theorem guardApp (a u) : guard a ⬝ u ≈β a ⬝ prepare u := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,dropWk,prepare,throughWk,one]
  exact .refl _

theorem readerApp (j u) : reader j ⬝ u ≈β j ⬝ (u ⬝ ident) := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,dropWk,one]
  exact .refl _

theorem readGuard (j) : reader j ≈β guard (reader j) := by
  apply Conv.symm
  apply Conv.abs
  have e : wk (reader j) = reader (wk j) := by
    simp [reader,wk,renRen,ident,up]
  rw [e]
  apply (readerApp _ _).trans
  apply (Conv.refl _).app
  exact (Par.beta (idle _) (idle _)).conv

theorem readPort {h} (ch : Closed h) (b) : portH h b ⬝ ident ≈β h ⬝ b := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,dropWk,one,fixed (DeedProbe.delaySafe ch).1]
  exact (((Rows.identity _).app (.refl _)).trans (DeedProbe.force ch)).app (.refl _)

theorem instantiatePort {h} (ch : Closed h) (s b) :
    sub s (portH h b) = portH h (sub s b) := by
  unfold portH
  rw [sub,sub,sub,sub,sub,fixed (DeedProbe.delaySafe ch).1,throughWk]
  rfl

theorem instantiateGuard (s a) : sub s (guard a) = guard (sub s a) := by
  simp only [guard,sub,throughWk]; rfl

theorem forcedGuard {a b u z} (k : Rigid b)
    (e : b ⬝ a ⬝ u ≈β b ⬝ guard a ⬝ z) : a ≈β guard a :=
  (cancel k k (cancel (rigidApp k _) (rigidApp k _) e).1).2

theorem guardSame {a b h} (ch : Closed h) (ok : h ⬝ b ≈β h ⬝ eta b) :
    let u := portH h b
    let z := portH h (eta b)
    (b ⬝ a ⬝ (a ⬝ u) ≈β b ⬝ guard a ⬝ (a ⬝ u) ↔
      b ⬝ a ⬝ (a ⬝ u) ≈β b ⬝ guard a ⬝ (a ⬝ z)) := by
  intro u z
  by_cases isLam : ∃ p, b ≈β lam p
  · obtain ⟨p,e⟩ := isLam
    have f : b ≈β eta b := e.trans ((etaLam p).symm.trans (etaCongr e.symm))
    have g : u ≈β z := ((Conv.refl _).app (f.map wk (fun j => j.rename _))).abs
    exact changeSides (.refl _) ((Conv.refl _).app ((Conv.refl _).app g))
  · have k : Rigid b := fun p j => isLam ⟨p,j⟩
    constructor
    · intro e
      have f := forcedGuard k e
      have g := (changeSides (readPort ch b) (readPort ch (eta b))).mpr ok
      have i : prepare u ≈β prepare z := (g.map wk (fun j => j.rename _)).abs
      have step (t) := (f.app (.refl t)).trans (guardApp a t)
      exact ((Conv.refl _).app f).app ((step u).trans (((Conv.refl _).app i).trans (step z).symm))
    · exact fun e => ((Conv.refl _).app (forcedGuard k e)).app (.refl _)

def left (n h) := v n ⬝ v (n+1) ⬝ (v (n+1) ⬝ portH h (v n))
def right (n h b) := v n ⬝ guard (v (n+1)) ⬝ (v (n+1) ⬝ portH h b)

theorem guardInputs {h} (c : Closed h) (n) :
    Input (n+2) (left n h) ∧ Input (n+2) (right n h (v n)) ∧
    Input (n+2) (right n h (eta (v n))) := by
  have cl := bigger (DeedProbe.delaySafe c).1 (n+3)
  have nf := (DeedProbe.delaySafe c).2.1
  simp [Input,Neutral,Head,left,right,guard,prepare,portH,eta,wk,ident,cl,nf,up]

def Faithful (j : T) := ∀ ⦃a b⦄, j ⬝ a ≈β j ⬝ b → a ≈β b

theorem closedReader {j} (cj : Closed j) : Closed (reader j) := by
  unfold reader wk
  rw [fixedRen cj]
  exact ⟨bigger cj _,Nat.zero_lt_succ _,bigger DeedProbe.safeI.1 _⟩

theorem readerLoss {j n c} (hc : Markers (n+2) c) (cj : Closed j) (fj : Faithful j) :
    ¬ Point Closed (n+2) c (reader j) := by
  obtain ⟨_,_,_,hs,hn,hb,all⟩ := Programs.enumeration
  obtain ⟨h,ch,ok,bad⟩ := Plotkin.witness hs hn hb all
  obtain ⟨a,b,d⟩ := guardInputs ch n
  have obs : Same (n+2) (left n h) (right n h (v n)) (left n h) (right n h (eta (v n))) := by
    intro s
    simp only [left,right,sub,instantiateGuard,instantiatePort ch,subEta]
    exact guardSame ch (ok _ (s.property n (by omega)))
  have cx := closedReader cj
  intro point
  have e := point _ _ _ _ a b a d ((rows hc a b a d).mpr obs)
  simp only [originalRow,left,right,sub,instantiateGuard,instantiatePort ch,subEta,
    first cx,tail (Nat.lt_succ_self n)] at e
  have eq := e.mp (((Conv.refl _).app (readGuard j)).app (.refl _))
  have pair := (cancel (rigidApp (rigidVar n) _) (rigidApp (rigidVar n) _) eq).2
  have g := fj ((changeSides (readerApp _ _) (readerApp _ _)).mp pair)
  have z := (changeSides (readPort ch _) (readPort ch _)).mp g
  have k := z.inst (fun _ => v 0)
  simp only [sub,subEta,fixed ch] at k
  exact bad k

def Order (d : Nat) (x : T) := ∃ p, Rigid p ∧ x ≈β wrap d p

theorem depth {d e p q} (a : Rigid p) (b : Rigid q)
    (h : wrap d p ≈β wrap e q) : d = e ∧ p ≈β q := by
  induction d generalizing e with
  | zero =>
    cases e with
    | zero => exact ⟨rfl,h⟩
    | succ _ => exact (a _ h).elim
  | succ _ ih =>
    cases e with
    | zero => exact (b _ h.symm).elim
    | succ _ =>
      obtain ⟨k,l⟩ := ih ((wrap_iff 1 _ _).mp h)
      exact ⟨congrArg Nat.succ k,l⟩

theorem noHead {x d p} (h : x ≈β wrap d p) (r : ∀ s, Rigid (sub s p)) : ¬ HasHead x := by
  rintro ⟨e,i,ys,_,f⟩
  have rp : Rigid p := by simpa using r v
  have g := (depth rp (stackRigid (rigidVar i) ys) (h.symm.trans f)).2
  let s : Env := fun _ => wrap ys.length ident
  have k := g.inst s
  rw [stackMap] at k
  have t := DeedProbe.discard (k:=0) (n:=ys.length) (ys.map (sub s)) (by simp) (by simp)
  exact r s (v 0) (k.trans t)

theorem infiniteNoHead {x} (h : InfiniteOrder x) : ¬ HasHead x := by
  rintro ⟨d,i,ys,hi,e⟩
  obtain ⟨p,f⟩ := h (d+1)
  have g : wrap (d+1) p = wrap d (lam p) := by
    clear e f hi
    induction d with
    | zero => rfl
    | succ _ ih => exact congrArg lam ih
  rw [g] at f
  exact stackRigid (rigidVar i) ys p ((wrap_iff ..).mp (e.symm.trans f))

def storeArg (d : Nat) := wrap (d+1) (loop ⬝ v d)

theorem storeClosed (d) : Closed (storeArg d) :=
  (scopeWrap ..).mpr ⟨bigger (by simp [Closed,loop,delta]) _,Nat.lt_succ_self d⟩

theorem storeRead (d u) :
    storeArg d ⬝ u ≈β wrap d (loop ⬝ row d u d) :=
  residual d (loop ⬝ v d) u

theorem unweaken {x y} (h : wk x ≈β wk y) : x ≈β y := by
  have g := h.inst (one ident)
  rwa [dropWk,dropWk] at g

theorem storeFaithful (d) : Faithful (storeArg d) := by
  intro x y e
  have g := (wrap_iff d _ _).mp ((changeSides (storeRead d x) (storeRead d y)).mp e)
  have f := (cancel rigidLoop rigidLoop g).2
  clear e g
  induction d with
  | zero => exact f
  | succ d ih => exact ih (unweaken f)

/-- Order means the exact number of exposed lambdas, irrespective of
whether a variable appears at the head after them. -/
theorem splitFinite {n c} (hc : Markers (n+2) c) (d : Nat) :
    ∃ x y, Closed x ∧ Closed y ∧ Order (d+1) x ∧ Order (d+1) y ∧
      ¬ HasHead x ∧ ¬ HasHead y ∧ Point Closed (n+2) c x ∧ ¬ Point Closed (n+2) c y := by
  have shell : Shell (wrap (d+1) loop) :=
    ⟨d+1,loop,by simp [Closed,loop,delta],.inl rigidLoop,rfl⟩
  refine ⟨_,reader (storeArg d),shell.closed,closedReader (storeClosed d),
    ⟨loop,rigidLoop,.refl _⟩,?_,noHead (d:=d+1) (p:=loop) (.refl _) (fun _ => rigidLoop),
    ?_,constantReturns hc shell,readerLoss hc (storeClosed d) (storeFaithful d)⟩
  · unfold reader wk
    rw [fixedRen (storeClosed d)]
    exact ⟨_,rigidApp rigidLoop _,(storeRead d _).abs⟩
  · unfold reader wk
    rw [fixedRen (storeClosed d)]
    exact noHead (d:=d+1) ((storeRead d _).abs) (fun _ => rigidApp rigidLoop _)

/-- This term unfolds to λh z.F h. No reduction can discard the stored h. -/
def rotor := lam (lam (lam (v 2 ⬝ v 2 ⬝ v 1)))
def forever := rotor ⬝ rotor

theorem foreverClosed : Closed forever := by simp [Closed,forever,rotor]

theorem unfoldForever : Par forever (lam (lam (forever ⬝ v 1))) :=
  .beta (idle _) (idle _)

/-- The parameter sits in the right child of the first application.
The left child may already have unfolded beneath its binders. -/
inductive Carries : T → T → Prop
  | start (x) : Carries x (forever ⬝ x)
  | mid {b} (x) : Carries (v 0) b → Carries x (lam b ⬝ x)
  | more {x b} : Carries (wk x) b → Carries x (lam b)

theorem Carries.inst {x p} (h : Carries x p) (s) : Carries (sub s x) (sub s p) := by
  induction h generalizing s with
  | start => rw [sub,fixed foreverClosed]; exact .start _
  | mid _ _ ih => exact .mid _ (ih (ext s))
  | more _ ih =>
    apply Carries.more
    rw [← throughWk]
    exact ih _

theorem Carries.step {x p q} (h : Carries x p) (e : Par p q) :
    ∃ y, Par x y ∧ Carries y q := by
  induction h generalizing q with
  | start =>
    have nf : Normal rotor := by simp [rotor,Head]
    cases e with
    | app f a =>
      refine ⟨_,a,?_⟩
      cases f with
      | app l r => rw [still nf l,still nf r]; exact .start _
      | beta l r =>
        rw [still (show Normal (lam (lam (v 2 ⬝ v 2 ⬝ v 1))) by simp [Head]) l,still nf r]
        exact .mid _ (.more (.start (v 1)))
  | mid _ _ ih =>
    cases e with
    | app f a =>
      cases f with
      | abs g =>
        obtain ⟨_,j,k⟩ := ih g
        cases j
        exact ⟨_,a,.mid _ k⟩
    | beta f a =>
      obtain ⟨_,j,k⟩ := ih f
      cases j
      exact ⟨_,a,k.inst (one _)⟩
  | more _ ih =>
    cases e with
    | abs f =>
      obtain ⟨_,g,k⟩ := ih f
      obtain ⟨_,j,rfl⟩ := unren g
      exact ⟨_,j,.more k⟩

theorem Carries.unique {p x y} (a : Carries x p) (b : Carries y p) : x ≈β y := by
  induction a generalizing y with
  | start => cases b; exact .refl _
  | mid => cases b; exact .refl _
  | more _ ih => cases b with | more k => exact unweaken (ih k)

theorem Carries.path {x p q n} (a : Carries x p) (r : Run n p q) :
    ∃ y, x ≈β y ∧ Carries y q := by
  induction r generalizing x with
  | nil => exact ⟨_,.refl _,a⟩
  | step h _ ih =>
    obtain ⟨_,b,k⟩ := a.step h
    obtain ⟨_,l,f⟩ := ih k
    exact ⟨_,b.conv.trans l,f⟩

theorem foreverFaithful : Faithful forever := by
  rintro x y ⟨_,_,_,a,b⟩
  obtain ⟨_,e,h⟩ := (Carries.start x).path a
  obtain ⟨_,f,g⟩ := (Carries.start y).path b
  exact e.trans ((h.unique g).trans f.symm)

theorem storedOrder (x : T) : InfiniteOrder (forever ⬝ x) := by
  intro d
  induction d generalizing x with
  | zero => exact ⟨_,.refl _⟩
  | succ _ ih =>
    obtain ⟨u,h⟩ := ih (wk x)
    refine ⟨u,(unfoldForever.conv.app (.refl _)).trans ?_⟩
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    exact h.abs

theorem splitInfinite {n c} (hc : Markers (n+2) c) :
    ∃ x y, Closed x ∧ Closed y ∧ InfiniteOrder x ∧ InfiniteOrder y ∧
      Point Closed (n+2) c x ∧ ¬ Point Closed (n+2) c y := by
  obtain ⟨x,cx,ix,ax⟩ := exampleAbsorbs
  refine ⟨x,reader forever,cx,closedReader foreverClosed,ix,?_,
    constantReturns hc ⟨0,x,cx,.inr ax,rfl⟩,readerLoss hc foreverClosed foreverFaithful⟩
  intro d
  cases d with
  | zero => exact ⟨_,.refl _⟩
  | succ d =>
    unfold reader wk
    rw [fixedRen foreverClosed]
    obtain ⟨_,e⟩ := storedOrder (v 0 ⬝ ident) d
    exact ⟨_,e.abs⟩

end FrontierResearch.Candidate
