import FrontierResearch.Folds
import FrontierResearch.Enumerate

/-! Apply the logical relation to the complete enumeration of raw syntax.
The decoder iterates into the function type Nat → T. -/
namespace FrontierResearch.Program
open T Enumerate Realizers Budget

theorem diagStepMaps : Maps diagStep := by
  let f (p : Nat × Nat) := choose p.1 (p.2+1,0) (fun i => (i,p.2+1))
  have e : diagStep = f := by
    funext p; obtain ⟨i,j⟩ := p; cases i <;> rfl
  rw [e]
  exact arg.left.test (arg.right.succ.both (litNat 0).const)
    (Maps.lam (arg.right.both arg.left.right.succ))

theorem diagMaps : Maps diag :=
  foldNat (f:=fun _ => diagStep) ((litNat 0).const.both (litNat 0).const |>.given.apply
    (litNat 0)) diagStepMaps.given.const (by intros; rfl)

theorem splitStepMaps : Maps split3Step := by
  let f (p : Nat × Nat) :=
    choose p.2 (p.1,1) (fun i => if i = 0 then (p.1,2) else (p.1+1,0))
  have e : split3Step = f := by
    funext p; obtain ⟨i,j⟩ := p; cases j with
    | zero => rfl
    | succ j => cases j <;> rfl
  rw [e]
  exact arg.right.test (arg.left.both (litNat 1).const)
    (Maps.lam (arg.right.cond (arg.left.left.both (litNat 2).const)
      (arg.left.left.succ.both (litNat 0).const)))

theorem splitMaps : Maps split3 :=
  foldNat (f:=fun _ => split3Step) ((litNat 0).const.both (litNat 0).const |>.given.apply
    (litNat 0)) splitStepMaps.given.const (by intros; rfl)

theorem decodeMaps : Maps decodeStep := by
  let f (d : Nat → T) (p : Nat × Nat) :=
    choose p.2 (v p.1) (fun i => if i = 0 then ap (d (diag p.1).1) (d (diag p.1).2)
      else lam (d p.1))
  have e : decodeStep = fun d n => f d (split3 n) := by
    funext d n
    unfold decodeStep f
    obtain ⟨k,j⟩ := split3 n
    cases j with
    | zero => rfl
    | succ j => cases j <;> rfl
  rw [e]
  have g : Maps f := by
    apply Maps.lam
    apply Maps.test arg.right.right arg.right.left.var
    apply Maps.lam
    have j : Maps (fun p : ((Nat → T) × (Nat × Nat)) × Nat => diag p.1.2.1) :=
      diagMaps.comp arg.left.right.left
    exact arg.right.cond ((arg.left.left.use j.left).node (arg.left.left.use j.right))
      (arg.left.left.use arg.left.right.left).binder
  exact Maps.lam ((g.comp arg.left).use (splitMaps.comp arg.right))

theorem fuelMaps : Maps fuelDecode :=
  foldNat (f:=fun _ => decodeStep) ((litTree (v 0)).const (α:=Nat) |>.given)
    decodeMaps.given.const (by intros; rfl)

theorem enumerationMaps : Maps Enumerate.enumerate := (fuelMaps.comp arg.succ).use arg

theorem emit : ∃ out, Closed out ∧ ∀ t, ∃ i, Path 0 (invoke out (num i)) (tree t) := by
  obtain ⟨out,c,h⟩ := enumerationMaps.given
  refine ⟨out,c,fun t => ?_⟩
  obtain ⟨i,rfl⟩ := covers t
  exact ⟨i,h i _ Path.nil⟩

end FrontierResearch.Program
