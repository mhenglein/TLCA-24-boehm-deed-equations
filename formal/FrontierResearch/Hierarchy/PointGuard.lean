import FrontierResearch.Hierarchy.PointArity
import FrontierResearch.Divergence

/-! A visible comparison against an unrestricted thunk at I already
prevents point recovery. The comparison can keep the raw thunk as well.
Only β conversion is used. -/
namespace FrontierResearch.Hierarchy.Guard
open T Rows Candidate Plotkin Trace
local infixl:72 " ⬝ " => T.ap

def Data (n : Nat) (t : T) := Scope n t ∧ Normal t

structure Syntax (V : T → T → T) (W : T → T → T → T) : Prop where
  subV : ∀ σ a k, sub σ (V a k) = V (sub σ a) (sub σ k)
  subW : ∀ σ a k y, sub σ (W a k y) = W (sub σ a) (sub σ k) (sub σ y)
  normV : ∀ {n a k}, Input n a → Data n k → Data n (V a k)
  normW : ∀ {n a k y}, Input n a → Data n k → Data n y → Data n (W a k y)

/-- An arbitrary visible equality suffices. No reduction behavior is
prescribed on either side of this equivalence. -/
def Tests (V : T → T → T) (W : T → T → T → T) (x : T) :=
  ∀ k y, V x k ≈β W x k y ↔ k ⬝ ident ≈β y

variable {V : T → T → T} {W : T → T → T → T} {x h : T}

theorem Syntax.congrV (g : Syntax V W) {k l} (a) (e : k ≈β l) : V a k ≈β V a l := by
  have n : Scope 2 (V (v 1) (v 0)) :=
    (g.normV (n:=2) (a:=v 1) (k:=v 0) (by simp [Input,Neutral,Head]) ⟨by simp,trivial⟩).1
  have r := subCongr (s:=push k (one a)) (r:=push l (one a)) n (by
    intro i hi
    cases i with
    | zero => exact e
    | succ => exact .refl _)
  rw [g.subV,g.subV] at r
  exact r

theorem Syntax.congrW (g : Syntax V W) {k l y z} (a) (e : k ≈β l) (d : y ≈β z) :
    W a k y ≈β W a l z := by
  have n : Scope 3 (W (v 2) (v 1) (v 0)) :=
    (g.normW (n:=3) (a:=v 2) (k:=v 1) (y:=v 0) (by simp [Input,Neutral,Head]) ⟨by simp,trivial⟩ ⟨by simp,trivial⟩).1
  have r := subCongr (s:=push y (push k (one a))) (r:=push z (push l (one a))) n (by
    intro i hi
    cases i with
    | zero => exact d
    | succ i => cases i with
      | zero => exact e
      | succ => exact .refl _)
  rw [g.subW,g.subW] at r
  exact r

def pre (V : T → T → T) (a : T) := lam (V (wk a) (v 0))
def post (W : T → T → T → T) (a : T) := lam (W (wk a) (v 0) (v 0 ⬝ ident))

theorem lawful (g : Syntax V W) {a} (l : pre V a ≈β post W a) {k y}
    (e : k ⬝ ident ≈β y) : V a k ≈β W a k y := by
  have d := ((wrap_iff 1 _ _).mp l).inst (one k)
  simp only [g.subV,g.subW,dropWk,sub,one,fixed DeedProbe.safeI.1] at d
  exact d.trans (g.congrW a (.refl _) e)

theorem honest (cx : Closed x) (t : Tests V W x) : pre V x ≈β post W x := by
  dsimp only [pre,post]
  rw [show wk x = x from fixedRen cx _]
  exact ((t _ _).mpr (.refl _)).abs

def field (h t) := v 0 ⬝ DeedProbe.delay h ⬝ v 0 ⬝ wk t
def inner (h b) := portH h (eta b)
def outer (W : T → T → T → T) (a h b t) :=
  lam (W (wk a) (wk (inner h b)) (field h t))

def lhs (V : T → T → T) (W : T → T → T → T) (a h b t) :=
  b ⬝ pre V a ⬝ V a (outer W a h b t)
def rhs (V : T → T → T) (W : T → T → T → T) (a h b t) :=
  b ⬝ post W a ⬝ W a (outer W a h b t) (V a (inner h b))

theorem forceOuter (g : Syntax V W) (ch : Closed h) (a b t) :
    outer W a h b t ⬝ ident ≈β W a (inner h b) (h ⬝ t) := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [g.subW,dropWk,dropWk]
  apply g.congrW _ (.refl _)
  exact ((Par.beta (p:=field h t) (idle _) (idle _)).conv).symm.trans (readPort ch t)

theorem subSides (g : Syntax V W) (ch : Closed h) (σ a b t) :
    sub σ (lhs V W a h b t) = lhs V W (sub σ a) h (sub σ b) (sub σ t) ∧
    sub σ (rhs V W a h b t) = rhs V W (sub σ a) h (sub σ b) (sub σ t) := by
  simp only [lhs,rhs,pre,post,outer,inner,field,g.subV,g.subW,sub,throughWk,
    instantiatePort ch,subEta,fixed (DeedProbe.delaySafe ch).1]
  exact ⟨rfl,rfl⟩

theorem valid (g : Syntax V W) (ch : Closed h) {t} (dt : Data 2 t) :
    Input 2 (lhs V W (v 1) h (v 0) t) ∧ Input 2 (rhs V W (v 1) h (v 0) t) := by
  have a : Input 2 (v 1) := by simp [Input,Neutral,Head]
  have aw : Input 3 (wk (v 1)) := by simp [Input,Neutral,Head,wk]
  have z : Data 3 (v 0) := ⟨by simp,trivial⟩
  have cl := bigger (DeedProbe.delaySafe ch).1 3
  have nf := (DeedProbe.delaySafe ch).2.1
  have u : Data 2 (inner h (v 0)) := by
    simp [Data,inner,portH,eta,wk,cl,nf,Head,up]
  have lift {q} (d : Data 2 q) : Data 3 (wk q) :=
    ⟨scopeRen d.1 (fun _ i => Nat.succ_lt_succ i),renNormal d.2 _⟩
  have f : Data 3 (field h t) := by
    simp [Data,field,cl,nf,Head,(lift dt).1,(lift dt).2]
  have k : Data 2 (outer W (v 1) h (v 0) t) := g.normW aw (lift u) f
  have l : Data 2 (pre V (v 1)) := g.normV aw z
  have r : Data 2 (post W (v 1)) :=
    g.normW aw z (show Data 3 (v 0 ⬝ ident) from by simp [Data,Head,ident])
  have side {p q} (b : Data 2 p) (d : Data 2 q) : Input 2 (v 0 ⬝ p ⬝ q) :=
    ⟨⟨⟨by simp,b.1⟩,d.1⟩,by simp [Head],by simp [Head],⟨by simp [Head],trivial,b.2⟩,d.2⟩
  exact ⟨side l (g.normV a k),side r (g.normW a k (g.normV a u))⟩

theorem outerCongr (g : Syntax V W) {b t u} (a h) (e : t ≈β u) :
    outer W a h b t ≈β outer W a h b u :=
  (g.congrW _ (.refl _) ((Conv.refl _).app (e.map wk (fun j => j.rename _)))).abs

theorem forced (g : Syntax V W) (ch : Closed h) {a b} (r : Rigid b)
    {t} (e : h ⬝ t ≈β h ⬝ eta b) :
    lhs V W a h b t ≈β rhs V W a h b t ↔ pre V a ≈β post W a := by
  constructor
  · intro d
    exact (cancel r r (cancel (rigidApp r _) (rigidApp r _) d).1).2
  · intro law
    have i := lawful g law ((readPort ch (eta b)).trans e.symm)
    have j := lawful g law ((forceOuter g ch a b t).trans i.symm)
    exact ((Conv.refl _).app law).app j

theorem same (g : Syntax V W) (ch : Closed h) {b} (a)
    (e : h ⬝ b ≈β h ⬝ eta b) :
    lhs V W a h b b ≈β rhs V W a h b b ↔
    lhs V W a h b (eta b) ≈β rhs V W a h b (eta b) := by
  by_cases isLam : ∃ p, b ≈β lam p
  · obtain ⟨p,z⟩ := isLam
    have f : b ≈β eta b := z.trans ((etaLam p).symm.trans (etaCongr z.symm))
    have d := outerCongr (b:=b) g a h f
    exact changeSides ((Conv.refl _).app (g.congrV a d))
      ((Conv.refl _).app (g.congrW a d (.refl _)))
  · have r : Rigid b := fun p j => isLam ⟨p,j⟩
    exact (forced g ch r e).trans (forced g ch r (.refl _)).symm

theorem binary {c} (hc : Markers 2 c) (cx : Closed x)
    (g : Syntax V W) (f : Tests V W x) : ¬ Point Closed 2 c x := by
  obtain ⟨_,_,_,hs,hn,hb,all⟩ := Programs.enumeration
  obtain ⟨h,ch,ok,bad⟩ := Plotkin.witness hs hn hb all
  let p := lhs V W (v 1) h (v 0)
  let q := rhs V W (v 1) h (v 0)
  obtain ⟨i,j⟩ := valid g ch (t:=v 0) ⟨by simp,trivial⟩
  obtain ⟨u,w⟩ := valid g ch (t:=eta (v 0)) (by simp [Data,eta,wk,Head])
  have view : Same 2 (p (v 0)) (q (v 0)) (p (eta (v 0))) (q (eta (v 0))) := by
    intro r
    simp only [p,q,(subSides g ch ..).1,(subSides g ch ..).2,subEta,sub]
    exact same g ch _ (ok _ (r.property 0 (by decide)))
  intro point
  have e := point _ _ _ _ i j u w ((rows hc i j u w).mpr view)
  simp only [Probe.originalRow,(subSides g ch ..).1,(subSides g ch ..).2,
    subEta,sub,first cx,tail (Nat.lt_succ_self 0)] at e
  have o := e.mpr ((forced g ch (rigidVar 0) (.refl _)).mpr (honest cx f))
  have d := (cancel (rigidApp (rigidVar 0) _) (rigidApp (rigidVar 0) _) o).2
  have a := (f ..).mp d
  have z := (f ..).mp (a.symm.trans (forceOuter g ch x (v 0) (v 0)))
  exact bad (z.symm.trans (readPort ch (eta (v 0))))

theorem obstruction {n c} (hc : Markers (n+2) c) (cx : Closed x)
    (g : Syntax V W) (f : Tests V W x) : ¬ Point Closed (n+2) c x :=
  fun j => binary (selectors 2) cx g f ((Arity.allArities hc (selectors 2) cx).mp j)

/-- Retaining the exact thunk does not suffice. This example has
a rigid head after two arguments. -/
def keep := lam (lam (loop ⬝ v 1 ⬝ (v 0 ⬝ (v 1 ⬝ ident))))
def run (a k) := a ⬝ k ⬝ ident
def compare (a k y) := a ⬝ k ⬝ lam (wk y)

theorem keepClosed : Closed keep := by simp [keep,Closed,loop,delta,ident]

theorem controls : Syntax run compare := by
  constructor
  · intros; rfl
  · intros; simp only [compare,sub,throughWk]
  · intro n a k h j
    exact ⟨⟨⟨h.1,j.1⟩,bigger DeedProbe.safeI.1 n⟩,by simp [Head],
      ⟨h.2.1,h.2.2,j.2⟩,trivial⟩
  · intro n a k y h j d
    exact ⟨⟨⟨h.1,j.1⟩,scopeRen d.1 (fun _ hi => Nat.succ_lt_succ hi)⟩,
      by simp [Head],⟨h.2.1,h.2.2,j.2⟩,renNormal d.2 _⟩

theorem applyKeep (k d) :
    keep ⬝ k ⬝ d ≈β loop ⬝ k ⬝ (d ⬝ (k ⬝ ident)) := by
  apply Conv.trans ((Par.beta (idle _) (idle _)).conv.app (.refl d))
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,ext,one,subRen,subId,fixed DeedProbe.safeI.1,
    fixed (show Closed loop from (tagClosed 0).1)]
  exact .refl _

theorem retains {k l d f} (e : keep ⬝ k ⬝ d ≈β keep ⬝ l ⬝ f) : k ≈β l :=
  (cancel rigidLoop rigidLoop (cancel (rigidApp rigidLoop _) (rigidApp rigidLoop _)
    ((changeSides (applyKeep k d) (applyKeep l f)).mp e)).1).2

theorem evaluates : Tests run compare keep := by
  intro k y
  have u := (applyKeep k ident).trans ((Conv.refl _).app (Rows.identity _))
  have d : lam (wk y) ⬝ (k ⬝ ident) ≈β y := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [dropWk]
    exact .refl _
  have w := (applyKeep k (lam (wk y))).trans ((Conv.refl _).app d)
  apply (changeSides u w).trans
  exact ⟨fun e => (cancel (rigidApp rigidLoop _) (rigidApp rigidLoop _) e).2,
    fun e => (Conv.refl _).app e⟩

theorem loses {n c} (hc : Markers (n+2) c) : ¬ Point Closed (n+2) c keep :=
  obstruction hc keepClosed controls evaluates

end FrontierResearch.Hierarchy.Guard
