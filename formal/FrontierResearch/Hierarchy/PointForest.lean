import FrontierResearch.Hierarchy.PointPair

/-! Collapse all pairs of leaves, keeping distinct labels even for
ordered pairs that use the same leaf twice. Iterate by height. -/
namespace FrontierResearch.Hierarchy.Fork
open T Rows Trace Plotkin Contexts Enumerate
local infixl:72 " ⬝ " => T.ap

namespace Tree

def old (i : Nat) := 2*i
def joinedLabel (i j : Nat) := 2*pairCode j i + 1

def collapse : Tree → Tree
  | leaf i => leaf (old i)
  | node f t => match f,t with
    | leaf i, leaf j => leaf (joinedLabel i j)
    | _,_ => node f.collapse t.collapse

def restore : Tree → Tree
  | leaf k => if k % 2 = 0 then leaf (k/2)
    else node (leaf (diag (k/2)).1) (leaf (diag (k/2)).2)
  | node f t => node f.restore t.restore

def height : Tree → Nat
  | leaf _ => 0
  | node f t => max f.height t.height + 1

theorem undo (t : Tree) : restore (collapse t) = t := by
  induction t with
  | leaf i => simp [collapse,restore,old]
  | node f t l r =>
    cases f <;> cases t
    · rename_i i j
      rw [collapse,restore,joinedLabel,if_neg (by omega),
        show (2*pairCode j i+1)/2 = pairCode j i by omega,diag_pair]
    all_goals exact apNode l r
where
  apNode {p q r s : Tree} (a : p = q) (b : r = s) : node p r = node q s := by rw [a,b]

theorem shorter (t : Tree) : t.collapse.height = t.height - 1 := by
  induction t with
  | leaf => rfl
  | node f t l r =>
    cases f <;> cases t <;> simp [collapse,height] at * <;> omega

def reverseArgs (z) := lam (lam (wk (wk z) ⬝ v 0 ⬝ v 1))

theorem reverseAt (z a b) : reverseArgs z ⬝ a ⬝ b ≈β z ⬝ b ⬝ a := by
  have h := full 2 (wk (wk z) ⬝ v 0 ⬝ v 1) (push b (one a))
  simp only [feed,fill,wrap,sub,wk,subRen,push,one,subId] at h
  exact h

theorem reverseRise (z) : wk (reverseArgs z) = reverseArgs (wk z) := by
  simp only [reverseArgs,wk,ren,up,renRen]

def oldTable (m) (a : Env) := table m (fun i => a (old i))
def pairTable (m) (a : Env) := table m (fun j => table m (fun i => a (joinedLabel i j)))
def selectEnv (m a) := push (reverseArgs (oldTable m a)) (one (pairTable m a))

variable {m i j : Nat} {t : Tree} {a : Env}

theorem oldAt (h : i < m) (a t) :
    reverseArgs (oldTable m a) ⬝ t ⬝ markers m i ≈β a (old i) ⬝ t :=
  (reverseAt ..).trans ((dispatch m (fun i => a (old i)) i h).app (.refl _))

theorem leafAt (h : i < m) (a) :
    sub (selectEnv m a) (showTree 0 m (leaf i)) ≈β eta (a (old i)) := by
  change lam (wk (reverseArgs (oldTable m a)) ⬝ v 0 ⬝ sub _ (markers m i)) ≈β _
  rw [fixed (selectorClosed h),reverseRise]
  apply Conv.abs
  apply Conv.trans (reverseAt ..)
  have y := (dispatch m (fun i => a (old i)) i h).map wk (fun s => s.rename _)
  change wk (oldTable m a ⬝ markers m i) ≈β wk (a (old i)) at y
  rw [show wk (oldTable m a ⬝ markers m i) =
      wk (oldTable m a) ⬝ markers m i by simp [wk,fixedRen (selectorClosed h)]] at y
  exact y.app (.refl _)

theorem pairAt (hi : i < m) (hj : j < m) (a) :
    sub (selectEnv m a) (showTree 0 m (node (leaf i) (leaf j))) ≈β a (joinedLabel i j) := by
  simp only [showTree,sub,fixed (selectorClosed hi),fixed (selectorClosed hj)]
  have h := dispatch m (fun j => table m (fun i => a (joinedLabel i j))) j hj
  exact (h.app (.refl _)).trans (dispatch m (fun i => a (joinedLabel i j)) i hi)

theorem invoke (h : t.width ≤ m) (c : ∀ i, eta (a i) ≈β a i) :
    sub (selectEnv m a) (showTree 0 m t) ≈β t.collapse.applyTo a := by
  induction t with
  | leaf i => exact (leafAt h a).trans (c _)
  | node f t l r =>
    rw [width,Nat.max_le] at h
    cases f with
    | node => exact (l h.1).app (r h.2)
    | leaf i =>
      cases t with
      | leaf j => exact pairAt h.1 h.2 a
      | node =>
        rw [showTree,sub,sub,sub,fixed (selectorClosed (show i < m from h.1))]
        exact (oldAt h.1 a _).trans ((Conv.refl _).app (r h.2))

end Tree

variable {n m k : Nat} {u : Nat → Tree} {x p q : T} {a : Env}

def instances (p x) (u : Nat → Tree) (a : Env) := sideAt p x (fun i => (u i).applyTo a)

def AllAbs (p q x) (u : Nat → Tree) :=
  ∀ a, (∀ i, eta (a i) ≈β a i) → instances p x u a ≈β instances q x u a

theorem lookup (cx : Closed x) (s : Scope (n+1) p) (d : FitsList n m u)
    (c : ∀ i, eta (a i) ≈β a i) :
    sub (Tree.selectEnv m a) (decoded p x m u) ≈β instances p x (Tree.collapse ∘ u) a := by
  rw [decoded,sideAt,subSub]
  apply subCongr s
  intro i hi
  cases i with
  | zero => rw [push,fixed cx]; exact .refl _
  | succ i => exact Tree.invoke (d i (by omega)) c

theorem sweep (cx : Closed x) (h : Simple x) (l : DataSide n p) (r : DataSide n q)
    (e : AllAbs p q x u) : AllAbs p q x (Tree.collapse ∘ u) := by
  obtain ⟨m,b⟩ := Observe.finiteBound n (fun i => (u i).width)
  have d : FitsList n m u := b
  have z := paired cx h l r d (e (Tree.key 0 m) (fun _ => etaLam _))
  intro a c
  exact (lookup cx l.1 d c).symm.trans ((z.inst _).trans (lookup cx r.1 d c))

theorem forest (cx : Closed x) (h : Simple x) (l : DataSide n p) (r : DataSide n q)
    (e : AllAbs p q x u) (b : ∀ i, i < n → (u i).height ≤ k)
    (g : Tree → T) (c : ∀ t, eta (g t) ≈β g t) :
    sideAt p x (g ∘ u) ≈β sideAt q x (g ∘ u) := by
  induction k generalizing u g with
  | zero =>
    have y {t} (s : Scope (n+1) t) :
        instances t x u (g ∘ Tree.leaf) = sideAt t x (g ∘ u) := by
      apply agree s
      intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        specialize b i (by omega)
        simp only [push,Function.comp_apply]
        cases j : u i with
        | leaf => rfl
        | node => rw [j,Tree.height] at b; omega
    exact (y l.1) ▸ (y r.1) ▸ e (g ∘ Tree.leaf) (fun _ => c _)
  | succ k ih =>
    have y : ∀ i, i < n → ((Tree.collapse ∘ u) i).height ≤ k := by
      intro i hi
      rw [Function.comp_apply,Tree.shorter]
      have := b i hi
      omega
    have z := ih (sweep cx h l r e) y (g ∘ Tree.restore) (fun _ => c _)
    have eq : (g ∘ Tree.restore) ∘ Tree.collapse ∘ u = g ∘ u := by
      funext i
      simp [Tree.undo]
    rwa [eq] at z

theorem fromFree (cx : Closed x) (e : instances p x u v ≈β instances q x u v) :
    AllAbs p q x u := by
  intro a _
  have y (t : Tree) : sub a (t.applyTo v) = t.applyTo a := by
    induction t with
    | leaf => rfl
    | node _ _ l r => simp only [Tree.applyTo,sub,l,r]
  have eq : (fun i => sub a (push x (fun j => (u j).applyTo v) i)) =
      push x (fun j => (u j).applyTo a) := by
    funext i
    cases i with
    | zero => exact fixed cx _
    | succ i => exact y _
  have j := e.inst a
  simp only [instances,sideAt,subSub,eq] at j
  exact j

/-- Fields can be indexed by the trees themselves. Repeated trees
are assigned consistently and all distinct trees are independent. -/
theorem independence (cx : Closed x) (h : Simple x) (l : DataSide n p) (r : DataSide n q)
    (e : instances p x u v ≈β instances q x u v) (g : Tree → T) :
    sideAt p x (eta ∘ g ∘ u) ≈β sideAt q x (eta ∘ g ∘ u) := by
  obtain ⟨k,b⟩ := Observe.finiteBound n (fun i => (u i).height)
  exact forest cx h l r (fromFree cx e) b (eta ∘ g) (fun _ => etaLam _)

end FrontierResearch.Hierarchy.Fork
