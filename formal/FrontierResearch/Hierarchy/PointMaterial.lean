import FrontierResearch.Hierarchy.PointPacking

/-! Raw material in a private controller. Data need no closedness or
normality. Use a local model of terms, distinct from the model for
codes of syntax. -/
namespace FrontierResearch.Hierarchy.Binary
open T Budget Program Realizers
local infixl:72 " ⬝ " => T.ap

@[instance_reducible] def material : Model T := ⟨fun x t => Path 0 t x,joinFree⟩
@[instance_reducible] def truth : Model Bool := ⟨fun b t => Path 0 t (num b.toNat),joinFree⟩
attribute [local instance] material truth
variable {α : Type} [Model α]

theorem literal {t} (c : Closed t) : Given (t : T) := ⟨t,c,Path.nil⟩

theorem applyRaw {f h : α → T} (a : Maps f) (b : Maps h) :
    Maps (fun i => f i ⬝ h i) := by
  obtain ⟨p,l⟩ := a
  obtain ⟨q,r⟩ := b
  exact ⟨p ⬝ q,fun x u e => applyFree (l x u e) (r x u e)⟩

theorem packRaw {f h : α → T} (a : Maps f) (b : Maps h) :
    Maps (fun i => tuple (f i) (h i)) := by
  obtain ⟨p,l⟩ := a
  obtain ⟨q,r⟩ := b
  refine ⟨tuple p q,fun x u e => ?_⟩
  rw [run,subTuple]
  exact tuplePath (l x u e) (r x u e)

theorem digitRaw {f : α → Nat} (a : Maps f) : Maps (fun i => num (f i)) := by
  obtain ⟨t,h⟩ := a
  exact ⟨t,h⟩

theorem seeRaw {f : α → T} {j} (a : Maps f) (hj : j < 3) : Maps (fun i => see j (f i)) :=
  applyRaw a (literal (t:=wrap 3 (v 0 ⬝ v j)) ⟨Nat.zero_lt_succ _,hj⟩).const

theorem yes (b : Bool) : Given b := ⟨_,numClosed b.toNat,Path.nil⟩

theorem whenBit {β : Type} [Model β] {b : α → Bool} {p q : α → β}
    (a : Maps b) (y : Maps p) (z : Maps q) :
    Maps (fun x => if b x then p x else q x) := by
  have m : Maps (fun x => (b x).toNat) := by obtain ⟨t,h⟩ := a; exact ⟨t,h⟩
  have e : (fun x => if b x then p x else q x) =
      fun x => if (b x).toNat = 0 then q x else p x := by
    funext x; cases b x <;> rfl
  rw [e]
  exact m.cond z y

theorem xorBits {a b : α → Bool} (p : Maps a) (q : Maps b) :
    Maps (fun x => a x ^^ b x) := by
  have e : (fun x => a x ^^ b x) =
      fun x => if a x then (if b x then false else true) else b x := by
    funext x; cases a x <;> cases b x <;> rfl
  rw [e]
  exact whenBit p (whenBit q (yes _).const (yes _).const) q

theorem vectorZero : Given zero := ((yes false).const (α:=Nat)).given

theorem addMap {a b : α → Bits} (p : Maps a) (q : Maps b) :
    Maps (fun x => add (a x) (b x)) :=
  Maps.lam (xorBits ((p.comp arg.left).use arg.right) ((q.comp arg.left).use arg.right))

theorem bitMap : Maps bit := by
  have e : bit = fun i j => if Program.same i j = 0 then true else false := by
    funext i j
    unfold bit Program.same
    split
    · simp [show i ≠ j by omega]
    · split
      · simp [show i ≠ j by omega]
      · simp [show i = j by omega]
  rw [e]
  exact Maps.lam (((sameMaps.comp arg.left).use arg.right).cond (yes _).const (yes _).const)

theorem vecMap : Maps vec := by
  apply foldNat (f:=fun n rec' f =>
    tuple (rec' f) (rec' (fun g => f (add g (bit n)))))
  · exact (arg.use vectorZero.const).given
  · apply Maps.lam
    apply Maps.lam
    apply packRaw (arg.left.right.use arg.right)
    apply Maps.use arg.left.right
    exact Maps.lam (arg.left.right.use (addMap arg.right
      (bitMap.comp arg.left.left.left)))
  · intros; rfl

theorem readMap : Maps read := by
  apply foldNat (f:=fun n rec' g x =>
    rec' g (if g n then see 1 x else see 2 x))
  · exact arg.given.const.given
  · apply Maps.lam
    apply Maps.lam
    apply Maps.lam
    exact (arg.left.left.right.use arg.left.right).use
      (whenBit (arg.left.right.use arg.left.left.left)
        (seeRaw arg.right (by decide)) (seeRaw arg.right (by decide)))
  · intros; rfl

end FrontierResearch.Hierarchy.Binary
