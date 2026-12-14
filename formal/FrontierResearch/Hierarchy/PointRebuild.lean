import FrontierResearch.Hierarchy.PointReadCube

/-! Restore the descendants of a vector before duplicating it.
The zero-cost case is preservation and requires no restoration. -/
namespace FrontierResearch.Hierarchy.Binary
open T Budget Program Realizers Rows Trace
local infixl:72 " ⬝ " => T.ap

variable {c : Controller} {n : Nat} {l r : T} {u : Data}

theorem Shade.restore {w t z} (s : Shade c n l r u t) (p : Step w t z) :
    Restored w z (Shade c n l r u) := by
  induction s generalizing z with
  | @leaf m a b f u h x y k =>
    obtain ⟨d,v,_,i,j,q,o⟩ := frameStep p
    obtain ⟨g,rfl,bg⟩ := vecStep q
    have dx := i.par.conv.symm.trans x
    have vy := j.par.conv.symm.trans y
    have eq (s) : trim n m (g (clip m s)) ≈β u s :=
      (trimCongr _ _ (bg _ (clipBelow m s)).par.conv.symm).trans (k s)
    rcases o with rfl|⟨rfl,path⟩
    · exact ⟨_,.nil,fun _ => rfl,.leaf h dx vy eq⟩
    · exact ⟨_,joinFree path (openState ..),by simp,.grow h dx vy eq⟩
  | @fork m f u _ ih =>
    obtain ⟨a,b,v,i,j,q,o⟩ := frameStep p
    cases still (p:=ident) trivial i.par
    cases still (p:=ident) trivial j.par
    obtain ⟨g,p',e,y⟩ := repair w (fun k => Shade c n l r (transpose u (add k (bit m))))
      (fun k h _ => ih k h) q
    rcases o with rfl|⟨rfl,path⟩
    · exact ⟨_,(p'.arg _).app _,fun t => by rw [e t]; rfl,.fork y⟩
    · exact ⟨_,joinFree path (joinFree ((p'.arg _).app _) (openBox ..)),by simp,.shift y⟩
  | top _ ih =>
    cases p with
    | app a b =>
      rw [tagStill a.par]
      obtain ⟨_,j,h,q⟩ := ih b
      exact ⟨_,j.arg _,fun k => congrArg (T.ap _) (h k),.top q⟩

theorem complete (c n l r u) : Completes (Shade c n l r u) := by
  intro t v h k
  obtain ⟨w,g,_,j⟩ := h.restore (Budget.unrestricted k)
  exact ⟨w,g,j⟩

theorem kept (c n l r u) : Kept (Shade c n l r u) := by
  intro t v h k
  obtain ⟨w,_,g,j⟩ := h.restore k
  exact (g rfl).symm ▸ j

theorem stateKernel (c n a b f l r g) : Y c n a b f ≈β Y c n l r g ↔
    a ≈β l ∧ b ≈β r ∧ ∀ h, Below n h → f h ≈β g h := by
  constructor
  · intro e
    obtain ⟨_,p,q⟩ := projectEqual (complete c n a b _) (complete c n l r _)
      (kept c n a b _) (kept c n l r _)
      (Shade.initial ..) (Shade.initial ..) e
    obtain ⟨x,y,z⟩ := p.unique q
    exact ⟨x,y,fun h u => by simpa only [u.clipped] using z h⟩
  · rintro ⟨x,y,z⟩
    exact stateCongr c x y z

end FrontierResearch.Hierarchy.Binary
