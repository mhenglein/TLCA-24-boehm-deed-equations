import FrontierResearch.Dispatch

/-! Exact quotients of β-classes by a stream of pairs. Only the command
skeleton carries a weight. In particular, the two data fields can be
arbitrary, possibly divergent terms. -/
namespace FrontierResearch.Hierarchy.Quotient
open T Commands Budget Trace Observe Program Realizers
local infixl:72 " ⬝ " => T.ap

def fee (test : T → Int) (a : Env) : Nat → Int
  | 0 => 0
  | i+1 => -test (a i)

inductive Mass (s : Alphabet) (test : T → Int) (a : Env) : T → Int → Prop where
  | f {i x z w} : Mass s test a z w → Mass s test a (F s i x z) (test x + w)
  | g {i} : Mass s test a (G s i) (fee test a i)
  | pair {x y u w} : Mass s test a x u → Mass s test a y w →
      Mass s test a (Commands.pair x y) (u + w)

variable {s : Alphabet} {test : T → Int} {a b : Env}

theorem Mass.unique {p u v} (i : Mass s test a p u) (j : Mass s test a p v) : u = v := by
  induction i generalizing v with
  | @f i x z w _ ih =>
    generalize e : F s i x z = t at j
    cases j with
    | f q =>
      simp only [F,ask,Commands.call,ap.injEq] at e
      obtain ⟨⟨⟨⟨_,_⟩,rfl⟩,rfl⟩,_⟩ := e
      rw [ih q]
    | g | pair => cases e
  | @g i =>
    generalize e : G s i = t at j
    cases j with
    | g =>
      simp only [G,ask,Commands.call,ap.injEq] at e
      rw [s.inj e.1.1.1.2]
    | f | pair => cases e
  | pair _ _ l r =>
    cases j with
    | pair p q => rw [l p,r q]

theorem Mass.advance (i x) {z w} (h : Mass s test a z w) :
    Mass s test a (nextF s i (a i) x z) (test x + w) := by
  have e : test x + w = test (a i) + ((test x + fee test a (i+1)) + w) := by
    rw [fee]
    omega
  rw [e]
  exact .f (.pair (.f .g) h)

theorem refill (s : Alphabet) (agree : ∀ i, test (a i) = test (b i)) (i) :
    Mass s test a (nextG s i (b i)) (fee test a i) := by
  have e : fee test a i = (test (b i) + fee test a (i+1)) + fee test a i := by
    rw [fee,agree i]
    omega
  rw [e]
  exact .pair (.f .g) .g

theorem Mass.finish (r : Rules s a b) (agree : ∀ i, test (a i) = test (b i))
    (stable : ∀ {u v}, u ≈β v → test u = test v)
    {p v w q} (h : Mass s test a p v) (step : Step w p q) :
    ∃ t, Path 0 q t ∧ (w = false → q = t) ∧ Mass s test a t v := by
  induction h generalizing q with
  | @f i x z v _ ih =>
    obtain ⟨y,_,hy,k,g⟩ := splitAsk (by decide) step
    obtain ⟨_,p,e,j⟩ := ih k
    rw [stable hy.par.conv]
    rcases g with rfl|⟨rfl,path⟩
    · exact ⟨_,callPath .nil p,fun t => congrArg (F _ i y) (e t),.f j⟩
    · exact ⟨_,joinFree path (joinFree (callPath .nil p) (r.f ..)),by simp,j.advance i y⟩
  | @g i =>
    obtain ⟨_,_,y,k,g⟩ := splitAsk (by decide) step
    cases still (p:=ident) trivial y.par
    cases still (p:=ident) trivial k.par
    rcases g with rfl|⟨rfl,path⟩
    · exact ⟨_,.nil,fun _ => rfl,.g⟩
    · exact ⟨_,joinFree path (r.g _),by simp,refill s agree i⟩
  | pair _ _ l m =>
    cases step with
    | app i k =>
      cases i with
      | app hd y =>
        rw [tagStill hd.par]
        obtain ⟨_,p,e,j⟩ := l y
        obtain ⟨_,q,f,g⟩ := m k
        exact ⟨_,applyFree (p.arg _) q,fun t => congr (congrArg Commands.pair (e t)) (f t),.pair j g⟩

theorem preserve (r : Rules s a b) (agree : ∀ i, test (a i) = test (b i))
    (stable : ∀ {u v}, u ≈β v → test u = test v)
    {x y} (e : H s 0 x ≈β H s 0 y) : test x = test y := by
  let P (u) := fun t => Mass s test a t u
  have complete (u) : Completes (P u) := by
    intro t v h k
    obtain ⟨w,g,_,j⟩ := h.finish r agree stable (Budget.unrestricted k)
    exact ⟨w,g,j⟩
  have kept (u) : Kept (P u) := by
    intro t v h k
    obtain ⟨w,_,g,j⟩ := h.finish r agree stable k
    exact (g rfl).symm ▸ j
  have init (t) : P (test t) (H s 0 t) := by
    show Mass ..
    simpa only [H,fee,Int.add_zero] using
      (Mass.f (i:=0) (x:=t) (Mass.g (s:=s) (test:=test) (a:=a) (i:=0)))
  obtain ⟨_,l,j⟩ := projectEqual (complete _) (complete _) (kept _) (kept _) (init x) (init y) e
  exact Mass.unique l j

/-- Equivalence closure on data. No congruence or substitution rule is imposed. -/
inductive Linked (a b : Env) : T → T → Prop where
  | beta {x y} : x ≈β y → Linked a b x y
  | edge (i) : Linked a b (a i) (b i)
  | symm {x y} : Linked a b x y → Linked a b y x
  | trans {x y z} : Linked a b x y → Linked a b y z → Linked a b x z

theorem exactKernel (r : Rules s a b) (x y) :
    H s 0 x ≈β H s 0 y ↔ Linked a b x y := by
  classical
  constructor
  · intro eq
    let test (z) : Int := if Linked a b x z then 1 else 0
    have law {u v} (h : Linked a b u v) : test u = test v := by
      have p : Linked a b x u ↔ Linked a b x v :=
        ⟨fun j => j.trans h, fun j => j.trans h.symm⟩
      simp only [test,p]
    have h := preserve (test:=test) r (fun i => law (.edge i)) (fun e => law (.beta e)) eq
    apply Classical.byContradiction
    intro bad
    simp [test,Linked.beta (a:=a) (b:=b) (Conv.refl x),bad] at h
  · intro h
    induction h with
    | beta e => exact (((Conv.refl _).app e).app (.refl _)).app (.refl _)
    | edge i => exact r.identify i
    | symm _ l => exact l.symm
    | trans _ _ l m => exact l.trans m

theorem explicitRules {l r : T} (hl : Closed l) (hr : Closed r)
    (left : ∀ i, Path 0 (invoke l (num i)) (tree (a i)))
    (right : ∀ i, Path 0 (invoke r (num i)) (tree (b i))) :
    let t := Program.dispatch l r
    Rules (alphabet t) (fun i => run (a i) (Budget.gate t)) (fun i => run (b i) (Budget.gate t)) := by
  intro t
  constructor
  · intro i x z
    apply joinFree (dispatchPath hl hr 1 (num i) x z)
    dsimp only [Program.branch]
    rw [advanceEq]
    apply joinFree (Program.select 1 _ _ _ (by decide))
    exact callPath (materialize (left i) (Budget.gate t)) .nil
  · intro i
    apply joinFree (dispatchPath hl hr 2 (num i) ident ident)
    dsimp only [Program.branch]
    rw [advanceEq]
    apply joinFree (Program.select 2 _ _ _ (by decide))
    exact ((runHPath _ _ (materialize (right i) (Budget.gate t))).arg (tag 2)).app _
  · intro x
    apply joinFree (dispatchPath hl hr 3 (num 0) x ident)
    dsimp only [Program.branch]
    rw [makeWEq]
    exact Program.select 3 _ _ _ (by decide)

/-- Free variables in either enumerated tree stand for the gate of the
resulting dispatcher. This permits literal references to the quotient. -/
theorem makeRules (ha : Maps a) (hb : Maps b) :
    ∃ t, Rules (alphabet t) (fun i => run (a i) (Budget.gate t)) (fun i => run (b i) (Budget.gate t)) := by
  obtain ⟨l,hl,u⟩ := ha.given
  obtain ⟨r,hr,w⟩ := hb.given
  exact ⟨_,explicitRules hl hr (fun i => u i _ Path.nil) (fun i => w i _ Path.nil)⟩

def node (s : Alphabet) (p : T) := tag 0 ⬝ H s 0 p
def reader (s : Alphabet) := lam (node s (v 0))

theorem subNode (s p σ) : sub σ (node s p) = node s (sub σ p) := by
  rw [node,sub,fixed (tagClosed _),subH]
  rfl

theorem read (s p) : reader s ⬝ p ≈β node s p := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subNode]
  exact .refl _

theorem readerClosed (s) : Closed (reader s) := by
  have ci : Closed ident := Nat.zero_lt_succ _
  have cg := askClosed s (c:=2) (i:=0) (by decide) ci ci
  exact ⟨Diagram.widen (tagClosed 0) (Nat.zero_le _),
    ⟨⟨⟨⟨⟨Diagram.widen (closedStart s) (Nat.zero_le _),
    Diagram.widen (selectorClosed (show 1 < 4 by decide)) (Nat.zero_le _)⟩,
    Diagram.widen (s.shut 0) (Nat.zero_le _)⟩,Nat.zero_lt_succ _⟩,
    Diagram.widen cg (Nat.zero_le _)⟩,Diagram.widen ci (Nat.zero_le _)⟩⟩

/-- The only free name in this piece of syntax is for the future gate. -/
def template := lam (tag 0 ⬝ runH (wk (v 0)) (num 0) (v 0))

theorem templateEq (t) : run template (Budget.gate t) = reader (alphabet t) := by
  rw [run,template,sub,sub,fixed (tagClosed 0),subRunH,throughWk,fixed (numClosed _)]
  change lam (tag 0 ⬝ runH (wk (Budget.gate t)) (num 0) (v 0)) = _
  rw [show wk (Budget.gate t) = Budget.gate t from fixedRen (gateData _).1 _]
  rfl

def InClass (P : T → Prop) (s : Alphabet) (x : T) :=
  ∃ t, P t ∧ x ≈β run t (reader s)

def Exact (P : T → Prop) (s : Alphabet) :=
  ∀ x y, H s 0 x ≈β H s 0 y ↔ x ≈β y ∨ InClass P s x ∧ InClass P s y

theorem starFrom {P : T → Prop} (ok : P ident) {f : Env}
    (inP : ∀ i, P (f i)) (covers : ∀ t, P t → ∃ i, f i = t)
    (h : Rules s (fun i => run (f i) (reader s)) (fun _ => ident)) : Exact P s := by
  have cl : InClass P s ident := ⟨ident,ok,.refl _⟩
  have change {x y} (e : x ≈β y) : InClass P s x → InClass P s y := by
    rintro ⟨u,a,g⟩
    exact ⟨u,a,e.symm.trans g⟩
  have push {x} : InClass P s x → H s 0 x ≈β H s 0 ident := by
    rintro ⟨u,a,g⟩
    obtain ⟨i,rfl⟩ := covers u a
    exact (exactKernel h ..).mpr ((Linked.beta g).trans (.edge i))
  intro x y
  constructor
  · intro e
    replace e := (exactKernel h ..).mp e
    induction e with
    | beta e => exact .inl e
    | edge i => exact .inr ⟨⟨_,inP i,.refl _⟩,cl⟩
    | symm _ ih =>
      rcases ih with g|⟨a,b⟩
      · exact .inl g.symm
      · exact .inr ⟨b,a⟩
    | trans _ _ j k =>
      rcases j with g|⟨a,b⟩ <;> rcases k with e|⟨c,d⟩
      · exact .inl (g.trans e)
      · exact .inr ⟨change g.symm c,d⟩
      · exact .inr ⟨a,change e b⟩
      · exact .inr ⟨a,d⟩
  · rintro (g | ⟨a,b⟩)
    · exact (exactKernel h ..).mpr (.beta g)
    · exact (push a).trans (push b).symm

theorem star {P : T → Prop} (ok : P ident) {f : Env} (hf : Maps f)
    (inP : ∀ i, P (f i)) (covers : ∀ t, P t → ∃ i, f i = t) :
    ∃ s, Exact P s := by
  let l (i) := run (f i) template
  have ml : Maps l := (subMaps.comp hf).use (litTree template).const.given.const
  obtain ⟨t,r⟩ := makeRules ml (b:=fun _ => ident) (litTree ident).const
  let s := alphabet t
  have h : Rules s (fun i => run (f i) (reader s)) (fun _ => ident) := by
    have e (i) : run (l i) (Budget.gate t) = run (f i) (reader s) := by
      unfold l
      rw [run,run,subSub]
      exact congrArg (fun u => run (f i) u) (templateEq _)
    simp only [e,show run ident (Budget.gate t) = ident from rfl] at r
    exact r
  exact ⟨s,starFrom ok inP covers h⟩

def betaTest : T → Nat
  | v _ => 0
  | lam p => betaTest p
  | ap f a => andN (headTest f) (andN (betaTest f) (betaTest a))

theorem betaMaps : Maps betaTest := by
  apply inspectTree (g:=fun _ => 0)
    (f:=fun f a => andN (headTest f.1) (andN f.2 a.2))
    (h:=fun b => b.2) (litNat 0).const
  · exact Maps.lam ((headMaps.comp arg.left.left).andN (arg.left.right.andN arg.right.right))
  · exact arg.right
  all_goals intros; rfl

theorem betaOK (t) : betaTest t = 0 ↔ Normal t := by
  induction t with
  | v => simp [betaTest]
  | lam _ h => exact h
  | ap _ _ l r => rw [betaTest,andOK,andOK,l,r,headOK,Normal]

theorem normalReader : ∃ s, Exact Normal s := by
  let f (i) := if betaTest (Enumerate.enumerate i) = 0 then Enumerate.enumerate i else ident
  apply star (f:=f) trivial ((betaMaps.cond arg (litTree ident).const).comp enumerationMaps)
  · intro i
    unfold f
    split
    · exact (betaOK _).mp ‹_›
    · exact trivial
  · intro t ht
    obtain ⟨i,rfl⟩ := Enumerate.covers t
    exact ⟨i,if_pos ((betaOK _).mpr ht)⟩

def All (_ : T) := True

theorem fullReader : ∃ s, Exact All s :=
  star trivial enumerationMaps (fun _ => trivial) (fun t _ => Enumerate.covers t)

theorem memberClosed (s) {x} (h : Closed x) : InClass All s x :=
  ⟨x,trivial,by rw [run,fixed h]; exact .refl _⟩

theorem hasClosed {P s x} (h : InClass P s x) : ∃ y, Closed y ∧ x ≈β y := by
  obtain ⟨u,_,e⟩ := h
  exact ⟨_,substituted (fun _ => readerClosed s) u,e⟩

end FrontierResearch.Hierarchy.Quotient
