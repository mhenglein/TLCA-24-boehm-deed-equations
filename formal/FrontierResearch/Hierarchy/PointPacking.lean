import FrontierResearch.Hierarchy.PointCorners

/-! Restoration may reduce individual copies differently, including the
copies below the binders of a literal vector. -/
namespace FrontierResearch.Hierarchy.Binary
open T Budget Program

def Restored (w : Bool) (t : T) (P : T → Prop) :=
  ∃ y, Path 0 t y ∧ (w = false → t = y) ∧ P y

theorem vecExt {n} {a b : Data} (eq : ∀ i, Below n i → a i = b i) :
    vec n a = vec n b := by
  induction n generalizing a b with
  | zero => exact eq _ (zeroBelow _)
  | succ n ih =>
    rw [vec,vec]
    exact congr (congrArg tuple (ih fun i u => eq i (u.raise (Nat.le_succ _))))
      (ih fun i u => eq _ u.flip)

theorem repair {n w t f} (cap : Bool) (P : Bits → T → Prop)
    (keep : ∀ g, Below n g → ∀ y, Step w (f g) y → Restored cap y (P g))
    (p : Step w (vec n f) t) :
    ∃ h, Path 0 t (vec n h) ∧ (cap = false → t = vec n h) ∧ ∀ g, Below n g → P g (h g) := by
  induction n generalizing t f P with
  | zero =>
    obtain ⟨y,path,e,j⟩ := keep _ (zeroBelow _) _ p
    refine ⟨fun _ => y,path,e,fun g u => ?_⟩
    rw [← u.clipped,clipZero]
    exact j
  | succ n ih =>
    obtain ⟨x,y,a,b,rfl⟩ := tupleStep p
    obtain ⟨l,j,e,k⟩ := ih P (fun g u => keep _ (u.raise (Nat.le_succ _))) a
    obtain ⟨r,q,d,m⟩ := ih (fun g => P (add g (bit n))) (fun g u => keep _ u.flip) b
    let h := fun g : Bits => if g n then r (add g (bit n)) else l g
    have cv : vec (n+1) h = tuple (vec n l) (vec n r) := by
      rw [vec]
      congr 1
      · exact vecExt fun g u => by simp [h,u n (Nat.le_refl n)]
      · exact vecExt fun g u => by simp [h,twice,show add g (bit n) n = true by
          simp [add,bit,u n (Nat.le_refl n)]]
    refine ⟨h,cv.symm ▸ tuplePath j q,fun u => ?_,fun g u => ?_⟩
    · rw [e u,d u,cv]
    · unfold h
      split
      next z => simpa only [twice] using m _ (u.right z)
      next z => exact k _ (u.left (Bool.eq_false_iff.mpr z))

theorem vecStep {n w t f} (p : Step w (vec n f) t) :
    ∃ h, t = vec n h ∧ ∀ g, Below n g → Step w (f g) (h g) := by
  obtain ⟨h,_,e,k⟩ := repair false (fun g => Step w (f g))
    (fun _ _ y u => ⟨y,.nil,fun _ => rfl,u⟩) p
  exact ⟨h,e rfl,k⟩

end FrontierResearch.Hierarchy.Binary
