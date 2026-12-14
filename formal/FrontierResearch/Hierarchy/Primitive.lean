import FrontierResearch.Hierarchy.Search

/-! Primitive recursion on naturals with parameters in products.
Finite input trees can also be folded. There is no evaluation oracle
in this definition. A result of zero denotes acceptance. -/
namespace FrontierResearch.Hierarchy
open T Program Realizers Budget
local infixl:72 " ⬝ " => T.ap

inductive Prim : {α β : Type} → [Model α] → [Model β] → (α → β) → Prop where
  | id {α : Type} [Model α] : Prim (fun a : α => a)
  | const {α : Type} [Model α] (n : Nat) : Prim (fun _ : α => n)
  | succ : Prim Nat.succ
  | left {α β : Type} [Model α] [Model β] : Prim (fun x : α × β => x.1)
  | right {α β : Type} [Model α] [Model β] : Prim (fun x : α × β => x.2)
  | pair {α β γ : Type} [Model α] [Model β] [Model γ] {f : α → β} {g : α → γ} :
      Prim f → Prim g → Prim (fun x => (f x,g x))
  | comp {α β γ : Type} [Model α] [Model β] [Model γ] {f : β → γ} {g : α → β} :
      Prim f → Prim g → Prim (fun x => f (g x))
  | iter {α : Type} [Model α] {p : α → Nat → Nat} {f : α → Nat → Nat → Nat} :
      Prim (fun x => p x 0) →
      Prim (fun t : (α × Nat) × Nat => f t.1.1 t.1.2 t.2) →
      (∀ x i, p x (i+1) = f x i (p x i)) →
      Prim (fun t : α × Nat => p t.1 t.2)
  | tree {p : T → Nat} {g : Nat → Nat} {f : Nat → Nat → Nat} {h : Nat → Nat} :
      Prim g → Prim (fun t : Nat × Nat => f t.1 t.2) → Prim h →
      (∀ i, p (v i) = g i) → (∀ x y, p (ap x y) = f (p x) (p y)) →
      (∀ x, p (lam x) = h (p x)) → Prim p

theorem Prim.maps {α β} [Model α] [Model β] {p : α → β} (h : Prim p) : Maps p := by
  induction h with
  | id => exact arg
  | const n => exact (litNat n).const
  | succ => exact arg.succ
  | left => exact arg.left
  | right => exact arg.right
  | pair _ _ a b => exact a.both b
  | comp _ _ a b => exact a.comp b
  | @iter α _ p f _ _ e z s =>
    have step : Maps f := Maps.lam (Maps.lam s)
    exact ((natRec z step e).comp arg.left).use arg.right
  | @tree p g f h _ _ _ v a b x y z =>
    exact foldTree (f:=f) x (Maps.lam y) z v a b

/-- A bounded test on a syntax tree and a stage gives a recognizer
in exactly the sense used by the earlier negative results. -/
theorem recognizes {D P : T → Prop} {f : T × Nat → Nat} (a : Prim f)
    (e : ∀ t, D t → (P t ↔ ∃ k, f (t,k) = 0)) : Semi.Recognizes D P := by
  have m : Maps (fun x k => f (x,k)) := Maps.lam a.maps
  obtain ⟨b,cb,g⟩ := m.given
  refine ⟨search b,searchClosed cb,?_⟩
  intro t ht
  have j : StageTest b (Realizers.tree t) (fun k => f (t,k)) := by
    intro i
    exact (show Path 0 _ (num (f (t,i))) from
      g t (Realizers.tree t) Path.nil i (num i) Path.nil).conv
  rw [e t ht]
  exact searchSpec cb (treeClosed t) j

theorem searchMap : Maps search := by
  have driverMap : Maps driver := by
    have checkMap : Maps (fun b => check b (v 1) (v 0)) := by
      unfold check invoke
      repeat first | apply Maps.node | exact arg | exact (litTree _).const
    exact ((checkMap.node (litTree _).const).node (litTree _).const).binder.binder.binder
  exact (((driverMap.node driverMap).node (litTree _).const).node (litTree _).const).binder

abbrev Matrix := (Nat × Nat) × Nat → Nat
def Total (f : Matrix) (e) := ∀ i, ∃ k, f ((e,i),k) = 0

theorem toTests {f : Matrix} (p : Prim f) :
    ∃ u : Nat → T, Maps u ∧ ∀ e, Tests (u e) (fun i => ∃ k, f ((e,i),k) = 0) := by
  have m : Maps (fun e i k => f ((e,i),k)) := Maps.lam (Maps.lam p.maps)
  obtain ⟨b,cb,g⟩ := m.given
  refine ⟨fun e => search (invoke b (num e)),searchMap.comp
    (((litTree b).const.node Diagonal.numeral).node (litTree ident).const),?_⟩
  intro e
  have cl : Closed (invoke b (num e)) := ⟨⟨cb,numClosed _⟩,by simp [ident]⟩
  have j (i) : StageTest (invoke b (num e)) (num i) (fun k => f ((e,i),k)) := by
    intro k
    exact (show Path 0 _ (num (f ((e,i),k))) from
      g e (num e) Path.nil i (num i) Path.nil k (num k) Path.nil).conv
  exact ⟨searchClosed cl,fun i => (searchSpec cl (numClosed i) (j i)).1,
    fun i => (searchSpec cl (numClosed i) (j i)).2⟩

end FrontierResearch.Hierarchy
