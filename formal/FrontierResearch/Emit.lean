import FrontierResearch.Filter

/-! Generating open histories and abstracted meanings. The only free
parameter of a sample program is the future protected operator. -/
namespace FrontierResearch.Program
open T Commands Realizers
local infixl:72 " ⬝ " => T.ap

variable {α : Type} [Model α]

theorem upMaps : Maps up := by
  have e : up = fun f i => choose i 0 (fun j => Nat.succ (f j)) := by
    funext f i; cases i <;> rfl
  rw [e]
  exact Maps.lam (arg.right.test (litNat 0).const
    (Maps.lam (arg.left.left.use arg.right).succ))

theorem renMaps : Maps (fun t r => ren r t) := by
  apply foldTree (g:=fun i r => v (r i)) (f:=fun a b r => a r ⬝ b r)
    (h:=fun a r => lam (a (up r)))
  · exact Maps.lam (arg.right.use arg.left).var
  · exact Maps.lam (Maps.lam
      ((arg.left.left.use arg.right).node (arg.left.right.use arg.right)))
  · exact Maps.lam (arg.left.use (upMaps.comp arg.right)).binder
  all_goals intros; rfl

theorem extMaps : Maps ext := by
  have e : ext = fun σ i => choose i (v 0) (fun j => ren Nat.succ (σ j)) := by
    funext σ i; cases i <;> rfl
  rw [e]
  apply Maps.lam
  apply Maps.test arg.right (litTree _).const
  apply Maps.lam
  exact (renMaps.comp (arg.left.left.use arg.right)).use arg.succ.given.const

theorem subMaps : Maps (fun t σ => sub σ t) := by
  apply foldTree (g:=fun i σ => σ i) (f:=fun a b σ => a σ ⬝ b σ)
    (h:=fun a σ => lam (a (ext σ)))
  · exact Maps.lam (arg.right.use arg.left)
  · exact Maps.lam (Maps.lam
      ((arg.left.left.use arg.right).node (arg.left.right.use arg.right)))
  · exact Maps.lam (arg.left.use (extMaps.comp arg.right)).binder
  all_goals intros; rfl

theorem padded (m : Nat) (a : Env) : Maps (padRow m a) := by
  induction m generalizing a with
  | zero =>
    have g : padRow 0 a = fun _ => ident := by funext i; simp [padRow]
    rw [g]
    exact (litTree ident).const
  | succ m ih =>
    let b := fun i => a (i+1)
    have g : padRow (m+1) a = fun i => choose i (a 0) (padRow m b) := by
      funext i
      cases i <;> simp [padRow,choose,b]
    rw [g]
    exact arg.test (litTree _).const (ih _).given.const

theorem Maps.wraps {p : α → T} (h : Maps p) (n) : Maps (fun x => wrap n (p x)) := by
  induction n with
  | zero => exact h
  | succ _ l => exact l.binder

def slotHead (d : Nat) := v d ⬝ v d

theorem Maps.slot {p : α → Nat} (h : Maps p) : Maps (fun x => slotHead (p x)) :=
  h.var.node h.var

theorem Maps.command {p x y : α → T} (h : Maps p) (c : Nat) (l : Maps x) (r : Maps y) :
    Maps (fun i => call (p i) c (num 0) (x i) (y i)) :=
  ((((h.node (litTree _).const).node (litTree _).const).node l).node r).node (litTree _).const

theorem Maps.mark {p x : α → T} (h : Maps p) (l : Maps x) :
    Maps (fun i => stamp (p i) (num 0) (x i)) :=
  h.command 1 l (h.command 2 (litTree _).const (litTree _).const)

theorem Maps.showPiece {p : α → T} {u : α → Piece} (h : Maps p) (j : Maps u) :
    Maps (fun i => showTerm (p i) (num 0) (u i)) :=
  j.left.cond j.right (h.command 3 (h.mark j.right) (litTree _).const)

theorem Maps.appendPiece {p : α → T} {u w : α → Piece}
    (h : Maps p) (j : Maps u) (l : Maps w) :
    Maps (fun i => extendPiece (p i) (num 0) (u i) (w i)) :=
  j.left.cond ((litNat 0).const.both (j.right.node (h.showPiece l)))
    ((litNat 1).const.both (((litTree (tag 1)).const.node (h.mark j.right)).node (h.showPiece l)))

theorem paintMaps {σ : Env} (j : Maps σ) :
    Maps (paint slotHead (num 0) σ) := by
  apply foldTree
    (g:=fun i d => if i < d then (0, v i) else (1, Commands.atom (σ (i-d))))
    (f:=fun a b d => extendPiece (slotHead d) (num 0) (a d) (b d))
    (h:=fun a d => (0, lam (showTerm (slotHead (d+1)) (num 0) (a (d+1)))))
  · apply Maps.lam
    exact arg.left.less arg.right ((litNat 0).const.both arg.left.var)
      ((litNat 1).const.both ((litTree (tag 0)).const.node (j.comp (arg.left.minus arg.right))))
  · exact Maps.lam (Maps.lam (arg.right.slot.appendPiece
      (arg.left.left.use arg.right) (arg.left.right.use arg.right)))
  · exact Maps.lam ((litNat 0).const.both
      (arg.right.succ.slot.showPiece (arg.left.use arg.right.succ)).binder)
  all_goals intros; rfl

def scriptA (n : Nat) (σ : Env) : Env :=
  fun i => (paint slotHead (num 0) (saved n σ) (listing.body i) 0).2

theorem scriptMaps {σ : Env} (a : Maps σ) (n) : Maps (scriptA n σ) :=
  ((paintMaps (a.wraps n) |>.comp listingMaps).use (litNat 0).const).right

theorem valueMaps {σ : Env} (a : Maps σ) (n) : Maps (rhs n σ listing) :=
  (litTree (tag 0)).const.node (((subMaps.comp listingMaps).use a.given.const).wraps n)

end FrontierResearch.Program
