import FrontierResearch.Programs
import FrontierResearch.Transfer

/-! A total filter. Zero denotes a successful test. The fallback is
a variable, so every address is valid. -/
namespace FrontierResearch.Program
open T Universal Observe Realizers Budget
local infixl:72 " ⬝ " => T.ap
variable {α β : Type} [Model α] [Model β]

theorem predecessor : Maps Nat.pred := by
  have e : Nat.pred = fun n => choose n 0 (fun i => i) := by
    funext n; cases n <;> rfl
  rw [e]
  exact arg.test (litNat 0).const arg.given.const

theorem subtract : Maps (fun i j : Nat => i - j) := by
  apply natRec (f:=fun _ _ k => Nat.pred k) arg (Maps.lam predecessor.given.const)
  exact fun _ _ => Nat.sub_succ ..

theorem Maps.minus {p q : α → Nat} (h : Maps p) (g : Maps q) :
    Maps (fun x => p x - q x) := (subtract.comp h).use g

theorem Maps.less {p q : α → Nat} {u w : α → β} (h : Maps p) (j : Maps q)
    (f : Maps u) (g : Maps w) : Maps (fun x => if p x < q x then u x else w x) := by
  have e : (fun x => if p x < q x then u x else w x) =
      fun x => if p x + 1 - q x = 0 then u x else w x := by
    funext x; split <;> split <;> first | rfl | omega
  rw [e]
  exact (h.succ.minus j).cond f g

def same (i j : Nat) := if i < j then 1 else if j < i then 1 else 0

theorem sameMaps : Maps same :=
  Maps.lam (arg.left.less arg.right (litNat 1).const
    (arg.right.less arg.left (litNat 1).const (litNat 0).const))

def hit : T → Nat → Nat
  | v i, j => same i j
  | ap f x, j => if hit f j = 0 then 0 else hit x j
  | lam b, j => hit b (j+1)

theorem hitOK (p i) : hit p i = 0 ↔ Occurs i p := by
  induction p generalizing i with
  | v =>
    simp only [hit,same,Occurs]
    split
    · omega
    · split <;> omega
  | ap p q l r =>
    rw [hit,Occurs,← l,← r]
    split <;> simp_all
  | lam _ h => exact h _

theorem hitMaps : Maps hit := by
  apply foldTree (g:=same)
    (f:=fun a b j => if a j = 0 then 0 else b j) (h:=fun a j => a (j+1)) sameMaps
  · apply Maps.lam
    apply Maps.lam
    exact (arg.left.left.use arg.right).cond (litNat 0).const
      (arg.left.right.use arg.right)
  · exact Maps.lam (arg.left.use arg.right.succ)
  all_goals intros; rfl

/-- Fold, retaining the child syntax as well as the recursive result. -/
theorem inspectTree {p : T → β} {g : Nat → β}
    {f : (T × β) → (T × β) → β} {h : (T × β) → β}
    (v0 : Maps g) (a : Maps f) (b : Maps h) (ev : ∀ i, p (v i) = g i)
    (ea : ∀ x y, p (ap x y) = f (x,p x) (y,p y))
    (el : ∀ x, p (lam x) = h (x,p x)) : Maps p := by
  have k : Maps (fun t => (t,p t)) := by
    apply foldTree (g:=fun i => (v i,g i))
      (f:=fun x y => (ap x.1 y.1,f x y)) (h:=fun x => (lam x.1,h x))
    · exact arg.var.both v0
    · exact Maps.lam ((arg.left.left.node arg.right.left).both ((a.comp arg.left).use arg.right))
    · exact arg.left.binder.both b
    · intro i; rw [ev]
    · intro x y; rw [ea]
    · intro x; rw [el]
  exact k.right

def headTest : T → Nat
  | lam _ => 1
  | _ => 0

def zeroTest : T → Nat
  | v i => i
  | _ => 1

theorem headMaps : Maps headTest :=
  foldTree (g:=fun _ => 0) (f:=fun _ _ => 0) (h:=fun _ => 1) (litNat 0).const
    (Maps.lam (litNat 0).const) (litNat 1).const (by intros; rfl) (by intros; rfl)
    (by intros; rfl)

theorem zeroMaps : Maps zeroTest :=
  foldTree (g:=fun i => i) (f:=fun _ _ => 1) (h:=fun _ => 1) arg
    (Maps.lam (litNat 1).const) (litNat 1).const (by intros; rfl) (by intros; rfl)
    (by intros; rfl)

def lastTest : T → Nat
  | ap f a => if zeroTest a = 0 then hit f 0 else 0
  | _ => 0

theorem lastMaps : Maps lastTest := by
  refine inspectTree (p:=lastTest) (g:=fun _ => 0)
    (f:=fun a b => if zeroTest b.1 = 0 then hit a.1 0 else 0) (h:=fun _ => 0)
    (litNat 0).const ?_ (litNat 0).const ?_ ?_ ?_
  · exact Maps.lam ((zeroMaps.comp arg.right.left).cond
      ((hitMaps.comp arg.left.left).use (litNat 0).const) (litNat 0).const)
  all_goals intros; rfl

theorem headOK (t) : headTest t = 0 ↔ Head t := by cases t <;> simp [Head,headTest]

theorem lastOK (t) : lastTest t = 0 ↔ ∀ f, t = ap f (v 0) → Occurs 0 f := by
  cases t with
  | v | lam => simp [lastTest]
  | ap f x =>
    have z : zeroTest x = 0 ↔ x = v 0 := by cases x <;> simp [zeroTest]
    simp only [lastTest,z]
    by_cases e : x = v 0
    · simp [e,hitOK]
    · simp [e]


def andN (x y : Nat) := if x = 0 then y else 1
theorem Maps.andN {x y : α → Nat} (a : Maps x) (b : Maps y) :
    Maps (fun i => Program.andN (x i) (y i)) := a.cond b (litNat 1).const

theorem andOK (x y) : andN x y = 0 ↔ x = 0 ∧ y = 0 := by
  unfold andN; split <;> simp_all

def normalTest : T → Nat
  | v _ => 0
  | lam p => andN (normalTest p) (lastTest p)
  | ap f a => andN (headTest f) (andN (normalTest f) (normalTest a))

theorem normalMaps : Maps normalTest := by
  apply inspectTree (g:=fun _ => 0)
    (f:=fun f a => andN (headTest f.1) (andN f.2 a.2))
    (h:=fun b => andN b.2 (lastTest b.1)) (litNat 0).const
  · exact Maps.lam ((headMaps.comp arg.left.left).andN (arg.left.right.andN arg.right.right))
  · exact arg.right.andN (lastMaps.comp arg.left)
  all_goals intros; rfl

theorem normalOK (t) : normalTest t = 0 ↔ Normal t ∧ EtaFree t := by
  induction t with
  | v => simp [normalTest]
  | lam _ h =>
    rw [normalTest,andOK,h,lastOK,etaAbs,Normal,and_assoc]
  | ap _ _ l r =>
    rw [normalTest,andOK,andOK,l,r,headOK,Normal,EtaFree]
    exact ⟨fun ⟨u,⟨w,x⟩,y,z⟩ => ⟨⟨u,w,y⟩,x,z⟩,
      fun ⟨⟨u,w,y⟩,x,z⟩ => ⟨u,⟨w,x⟩,y,z⟩⟩

def screen (t : T) :=
  if andN (headTest t) (normalTest t) = 0 then t else v 0

theorem accepted (t) : andN (headTest t) (normalTest t) = 0 ↔ Neutral t ∧ EtaFree t := by
  rw [andOK,headOK,normalOK,← and_assoc]
  rfl

def listing : Commands.Listing where
  body i := screen (Enumerate.enumerate i)
  good i := by
    unfold screen
    split
    · exact (accepted _).mp ‹_›
    · exact ⟨⟨by simp [Head],trivial⟩,trivial⟩
  covers p h e := by
    obtain ⟨i,rfl⟩ := Enumerate.covers p
    exact ⟨i,if_pos ((accepted _).mpr ⟨h,e⟩)⟩

theorem listingMaps : Maps listing.body :=
  ((headMaps.andN normalMaps).cond arg (litTree (v 0)).const).comp enumerationMaps

theorem filterChecks :
    screen (v 1 ⬝ lam (v 0)) = v 1 ⬝ lam (v 0) ∧
    screen (v 1 ⬝ lam (v 1 ⬝ v 0)) = v 0 ∧
    screen (v 1 ⬝ (ident ⬝ v 0)) = v 0 ∧
    screen (lam (v 0)) = v 0 := by decide

end FrontierResearch.Program
