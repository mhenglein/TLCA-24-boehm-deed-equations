import FrontierResearch.Basis
/-!
A stream of all closed terms up to beta conversion. The two lists are
levels of a breadth-first traversal of postfix stack programs. Neither
the traversal nor its completeness proof evaluates a generated program.
-/
namespace FrontierResearch.Programs
open T Basis
local infixl:72 " ⬝ " => T.ap

/-- Scott list constructors. A nonempty list also serves as a pair. -/
def node := lam (lam (lam (lam (v 0 ⬝ v 3 ⬝ v 2))))
def put (x y) := node ⬝ x ⬝ y
def fst (p) := p ⬝ ident ⬝ konst
def snd (p) := p ⬝ ident ⬝ second
def joinTop (s) := put (fst s ⬝ fst (snd s)) (snd (snd s))
def store (s back) :=
  put (put ident s) (put (put konst s) (put (put combS s) (put (joinTop s) back)))

def stepper :=
  lam (fst (v 0) ⬝ put (snd (v 0)) konst ⬝
    lam (lam (put (v 0) (store (v 1) (snd (v 2))))))
def output := lam (fst (fst (fst (v 0))))
def pack : List T → T
  | [] => konst
  | x :: xs => put x (pack xs)
def queue (f b) := put (pack f) (pack b)
def seed := queue [konst] []

theorem nodeRule (x y u g) : put x y ⬝ u ⬝ g ≈β g ⬝ x ⬝ y :=
  full 4 (v 0 ⬝ v 3 ⬝ v 2) (push g (push u (push y (one x))))

theorem left (x y) : fst (put x y) ≈β x :=
  (nodeRule ..).trans (full 2 (v 1) (push y (one x)))

theorem right (x y) : snd (put x y) ≈β y :=
  (nodeRule ..).trans (full 2 (v 0) (push y (one x)))

theorem fstCongr {x y} (h : x ≈β y) : fst x ≈β fst y :=
  (h.app (.refl _)).app (.refl _)
theorem sndCongr {x y} (h : x ≈β y) : snd x ≈β snd y :=
  (h.app (.refl _)).app (.refl _)
theorem putCongr {x y u w} (e : x ≈β y) (j : u ≈β w) : put x u ≈β put y w :=
  ((Conv.refl _).app e).app j
theorem storeCongr {u w} (s) (j : u ≈β w) : store s u ≈β store s w :=
  putCongr (.refl _) (putCongr (.refl _) (putCongr (.refl _) (putCongr (.refl _) j)))

theorem subPut (σ x y) : sub σ (put x y) = put (sub σ x) (sub σ y) := rfl
theorem subStore (σ x b) : sub σ (store x b) = store (sub σ x) (sub σ b) := rfl
theorem subFst (σ x) : sub σ (fst x) = fst (sub σ x) := rfl
theorem subSnd (σ x) : sub σ (snd x) = snd (sub σ x) := rfl

def handler (q) :=
  lam (lam (put (v 0) (store (v 1) (snd (ren Nat.succ (ren Nat.succ q))))))

theorem stepRule (f b) : stepper ⬝ put f b ≈β
    f ⬝ put (snd (put f b)) konst ⬝ handler (put f b) := by
  unfold stepper
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  exact ((left f b).app (.refl _)).app (.refl _)

theorem swap (b) : stepper ⬝ queue [] b ≈β queue b [] := by
  apply Conv.trans (stepRule _ _)
  apply Conv.trans (full 2 (v 1) (push (handler (queue [] b)) (one (put (snd (queue [] b)) konst))))
  exact putCongr (right ..) (.refl _)

theorem handle (q x y) : handler q ⬝ x ⬝ y ≈β put y (store x (snd q)) := by
  have h := full 2 (put (v 0) (store (v 1) (snd (ren Nat.succ (ren Nat.succ q))))) (push y (one x))
  rw [subPut,subStore,subSnd,subRen,subRen] at h
  have e : (fun i => fill 2 (push y (one x)) v (i.succ.succ)) = v := rfl
  rw [e,subId] at h
  exact h

def children (x : T) := [put ident x,put konst x,put combS x,joinTop x]

theorem process (x xs b) :
    stepper ⬝ queue (x::xs) b ≈β queue xs (children x ++ b) := by
  apply Conv.trans (stepRule (put x (pack xs)) (pack b))
  apply Conv.trans (nodeRule ..)
  apply Conv.trans (handle ..)
  exact putCongr (.refl _) (storeCongr x (right ..))

def Reach (q : T) := ∃ k, Nat.repeat (ap stepper) k seed ≈β q
def Visit (x : T) := ∃ xs b, Reach (queue (x :: xs) b)

theorem advance {q w} (h : Reach q) (j : stepper ⬝ q ≈β w) : Reach w := by
  obtain ⟨k,e⟩ := h
  exact ⟨k+1, ((Conv.refl stepper).app e).trans j⟩

theorem serve {s xs b} (h : Reach (queue xs b)) (m : s ∈ xs) : Visit s := by
  induction xs generalizing b with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp m with rfl|j
    · exact ⟨_,_,h⟩
    · exact ih (advance h (process ..)) j

theorem later {s xs b} (h : Reach (queue xs b)) (m : s ∈ b) : Visit s := by
  induction xs generalizing b with
  | nil => exact serve (advance h (swap b)) m
  | cons x xs ih =>
    exact ih (advance h (process ..)) (List.mem_append_right _ m)

theorem child {s t} (h : Visit s) (e : t ∈ children s) : Visit t := by
  obtain ⟨xs,b,j⟩ := h
  exact later (advance j (process ..)) (List.mem_append_left _ e)

def OnStack (s : T) := ∃ x, Visit x ∧ x ≈β s

theorem literal {s c} (j : OnStack s) (h : ∀ x, put c x ∈ children x) :
    OnStack (put c s) := by
  obtain ⟨_,v,e⟩ := j
  exact ⟨_,child v (h _),putCongr (.refl _) e⟩

theorem combine {f a s} (j : OnStack (put f (put a s))) : OnStack (put (ap f a) s) := by
  obtain ⟨x,v,e⟩ := j
  have t := (sndCongr e).trans (right ..)
  exact ⟨joinTop x,child v (by simp [children]),
    putCongr (((fstCongr e).trans (left ..)).app ((fstCongr t).trans (left ..)))
      ((sndCongr t).trans (right ..))⟩

theorem generate {p} (h : Built 0 p) {s} (j : OnStack s) : OnStack (put p s) := by
  generalize g : 0 = n at h
  induction h generalizing s with
  | var i => omega
  | app _ _ f a => exact combine (f (a j g) g)
  | I | K | S => exact literal j (by intro; simp [children])

theorem emit {p} (h : OnStack (put p konst)) :
    ∃ k, output ⬝ Nat.repeat (ap stepper) k seed ≈β p := by
  obtain ⟨x,⟨xs,b,k,e⟩,j⟩ := h
  refine ⟨k,?_⟩
  unfold output
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  have l : fst (Nat.repeat (ap stepper) k seed) ≈β pack (x::xs) :=
    (fstCongr e).trans (left ..)
  exact (fstCongr (((fstCongr l).trans (left ..)).trans j)).trans (left ..)

theorem enumeration :
    ∃ seed next out : T, Closed seed ∧ Closed next ∧ Closed out ∧
      ∀ b, Closed b → ∃ n, out ⬝ Nat.repeat (ap next) n seed ≈β b := by
  refine ⟨seed,stepper,output,?_,?_,?_,?_⟩
  · simp [Closed,seed,queue,pack,put,node,konst]
  · simp [Closed,stepper,fst,snd,put,store,node,joinTop,ident,konst,second,combS]
  · simp [Closed,output,fst,ident,konst]
  · intro b h
    obtain ⟨p,hp,e⟩ := complete h
    have start : OnStack konst := ⟨_,⟨[],[],0,.refl seed⟩,.refl _⟩
    obtain ⟨k,w⟩ := emit (generate hp start)
    exact ⟨k,w.trans e⟩

end FrontierResearch.Programs
