import FrontierResearch.Gate
import FrontierResearch.Collapse

/-! The syntax and intended reductions of three recursive commands.
Only the gate is permitted to inspect its selector and index. -/
namespace FrontierResearch.Commands
open T Budget Trace Diagram Observe
local infixl:72 " ⬝ " => T.ap

def atom (p : T) := tag 0 ⬝ p
def key (h x : T) := tag 1 ⬝ h ⬝ x
def pair (a b : T) := tag 2 ⬝ a ⬝ b

def call (z : T) (c : Nat) (i x a : T) := z ⬝ markers 4 c ⬝ i ⬝ x ⬝ a ⬝ ident

structure Alphabet where
  source : T
  num : Env
  shut : ∀ i, Closed (num i)
  nf : ∀ i, Normal (num i)
  inj : ∀ {i j}, num i = num j → i = j

variable (s : Alphabet)

def ask (c i : Nat) (x a : T) := call (start s.source) c (s.num i) x a
def answer (c i : Nat) (x a : T) := call (result s.source) c (s.num i) x a

def F (i : Nat) (x a : T) := ask s 1 i x a
def G (i : Nat) := ask s 2 i ident ident
def H (i : Nat) (x : T) := F s i x (G s i)
def W (h : T) := ask s 3 0 h ident
def state (p : T) := W s (H s 0 (atom p))

def nextF (i : Nat) (a x z : T) := F s i a (pair (H s (i+1) x) z)
def nextG (i : Nat) (b : T) := pair (H s (i+1) b) (G s i)
def nextW (h : T) := lam (W s (H s 0 (key (wk h) (v 0))))

structure Rules (a b : Env) : Prop where
  f : ∀ i x z, Path 0 (answer s 1 i x z) (nextF s i (a i) x z)
  g : ∀ i, Path 0 (answer s 2 i ident ident) (nextG s i (b i))
  w : ∀ h, Path 0 (answer s 3 0 h ident) (nextW s h)

theorem closedStart : Closed (start s.source) :=
  ⟨(gateData _).1,(gateData _).1⟩

theorem askSub {c} (hc : c < 4) (i x a σ) :
    sub σ (ask s c i x a) = ask s c i (sub σ x) (sub σ a) := by
  simp only [ask,call,sub,fixed (closedStart s),fixed (selectorClosed hc),fixed (s.shut _)]
  rfl

theorem subH (σ i x) : sub σ (H s i x) = H s i (sub σ x) := by
  unfold H F G
  rw [askSub _ (by decide),askSub _ (by decide)]
  rfl

theorem subW (σ x) : sub σ (W s x) = W s (sub σ x) :=
  askSub s (by decide) _ _ _ _

theorem subKey (σ h x) : sub σ (key h x) = key (sub σ h) (sub σ x) := rfl

theorem renAsk {c} (hc : c < 4) (i x a r) :
    ren r (ask s c i x a) = ask s c i (ren r x) (ren r a) := by
  simp only [ask,call,ren,fixedRen (closedStart s),fixedRen (selectorClosed hc),fixedRen (s.shut _)]
  rfl

theorem renH (i x r) : ren r (H s i x) = H s i (ren r x) := by
  unfold H F G
  rw [renAsk _ (by decide),renAsk _ (by decide)]
  rfl

theorem renW (x r) : ren r (W s x) = W s (ren r x) :=
  renAsk s (by decide) _ _ _ _

theorem askClosed {c i x a} (hc : c < 4) (hx : Closed x) (ha : Closed a) :
    Closed (ask s c i x a) :=
  ⟨⟨⟨⟨⟨closedStart s,selectorClosed hc⟩,s.shut i⟩,hx⟩,ha⟩,Nat.zero_lt_succ _⟩

theorem stateClosed {p} (h : Closed p) : Closed (state s p) := by
  have e : Closed ident := Nat.zero_lt_succ _
  exact askClosed s (by decide)
    (askClosed s (by decide) ⟨tagClosed _,h⟩ (askClosed s (by decide) e e)) e

theorem startCall (c i x a) : ask s c i x a ≈β answer s c i x a :=
  (((((release s.source).app _).app _).app _).app _).app _ |>.conv

variable {s} {a b : Env}

theorem Rules.expand (r : Rules s a b) (h) : W s h ≈β nextW s h :=
  (startCall ..).trans (r.w h).conv

theorem Rules.record (r : Rules s a b) (h x) :
    W s h ⬝ x ≈β W s (H s 0 (key h x)) := by
  apply Conv.trans ((r.expand h).app (.refl _))
  unfold nextW
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subW,subH,subKey,dropWk]
  exact .refl _

theorem Rules.ascend (r : Rules s a b) {i x y}
    (h : H s (i+1) x ≈β H s (i+1) y) : H s i x ≈β H s i y := by
  have expandH (u) : H s i u ≈β nextF s i (a i) u (G s i) :=
    (startCall ..).trans (r.f ..).conv
  apply (expandH _).trans
  apply Conv.trans _ (expandH _).symm
  exact ((Conv.refl _).app (((Conv.refl _).app h).app (.refl _))).app (.refl _)

/-- The overlap uses F on the right and G on the left. -/
theorem Rules.identify (r : Rules s a b) (i) : H s 0 (a i) ≈β H s 0 (b i) := by
  have h : G s i ≈β nextG s i (b i) := (startCall ..).trans (r.g i).conv
  have j : H s i (b i) ≈β nextF s i (a i) (b i) (G s i) :=
    (startCall ..).trans (r.f ..).conv
  have eq : H s i (a i) ≈β H s i (b i) :=
    (((Conv.refl _).app h).app (.refl _)).trans j.symm
  suffices ∀ k x y, H s k x ≈β H s k y → H s 0 x ≈β H s 0 y from this _ _ _ eq
  intro k x y p
  induction k with
  | zero => exact p
  | succ _ ih => exact ih (r.ascend p)

end FrontierResearch.Commands
