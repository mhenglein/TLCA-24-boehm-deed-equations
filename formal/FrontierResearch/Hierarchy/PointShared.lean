import FrontierResearch.Hierarchy.PointEdges
import FrontierResearch.Hierarchy.PointTemplate

/-! A family of patterns with a shared accessible first coordinate.
The second coordinate can have arbitrary shape and refer to the
candidate, with the parameter used only as data. -/
namespace FrontierResearch.Hierarchy.OpenLaw
open T Trace Rows Plotkin Terminal Contexts
local infixl:72 " ⬝ " => T.ap

def pull : Op where
  run _ t := lam (wk t ⬝ lam (lam (v 2 ⬝ v 1)))
  subst := by intros; simp only [sub,throughWk]; rfl
  congr _ h := ((wkCongr h).app (.refl _)).abs

def paired (o : Op) : Op where
  run a x := pair x (o a x)
  subst := by intros; rw [subPair,o.subst]
  congr h j := pairCongr j (o.congr h j)

theorem typedPull : Typed pull := by
  intro c e d a b p q _ r
  apply View.abs
  apply (r.rise true).generalApp
  exact .abs (.abs (View.smallApp (View.name (i:=2) (e:=enter (enter (enter e true) false) false)
    id) (.name (i:=1) (k:=false) (by simp [Le]))))

theorem typedPaired {o} (h : Typed o) : Typed (paired o) :=
  fun c _ _ _ _ _ _ g j => j.pair (h c g j)

theorem pulls (o) : Retrieves pull (paired o) := by
  intro a x
  let j := lam (lam (v 2 ⬝ v 1))
  have e : wk (pair x (o a x)) = pair (wk x) (wk (o a x)) := by simp only [wk,asSub,subPair]
  change lam (wk (pair x (o a x)) ⬝ j) ≈β ticket x
  rw [e]
  apply Conv.abs
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,dropWk,one]
  exact full 2 (v 2 ⬝ v 1) (push (wk (o a x)) (one (wk x)))

structure Field where
  expr : T
  data : Passive 2 0 expr

def fieldOp (f : Field) : Op where
  run a x := useTwo f.expr x a
  subst _ _ _ := twoSub f.data.1 ..
  congr h j := twoCongr f.data.1 j h

theorem typedField (f : Field) : Typed (fieldOp f) := by
  intro c e d a b p q h r
  apply (fromTemplate (σ:=push p (one a)) (τ:=push q (one b)) f.data.1 f.data.2.2 ?_).1
  intro i hi
  match i with
  | 0 => exact ⟨r,fun j => (j (v 0) rfl).elim⟩
  | 1 => exact ⟨h.gen,fun _ => h⟩
  | _+2 => omega

def pattern (f) := paired (fieldOp f)
def edges (l : List (Field × Field)) : Edges :=
  l.map (fun i => (pattern i.1,pattern i.2))

theorem shared (l) : Projects pull (edges l) ∧ Types (edges l) := by
  constructor
  · intro j e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
    exact ⟨pulls _,pulls _⟩
  · intro j e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
    exact ⟨typedPaired (typedField _),typedPaired (typedField _)⟩

theorem pairLaws {n m a} (hm : Markers (n+1) m) (ca : Ground.Lambda a)
    (l : List (Field × Field)) (h : Laws a (edges l)) :
    ∃ A s, Closed A ∧ Information.CleanDeed s ∧ s ⬝ m n ≈β A ∧
      Laws A (edges l) ∧ Reflecting n m a s :=
  realize hm ca typedPull (shared l).2 (shared l).1 h

end FrontierResearch.Hierarchy.OpenLaw
