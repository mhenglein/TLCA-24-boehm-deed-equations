import FrontierResearch.Reuse.Reflection

namespace FrontierResearch.Reuse
open T Rows Probe Diagram Plotkin
local infixl:72 " ⬝ " => T.ap

def atFirst (n : Nat) (p : T) := ren (fun _ => n) p

theorem copied {p} (h : Neutral p) (n) : Input (n+1) (atFirst n p) := by
  obtain ⟨_,e⟩ := finiteScope p
  exact ⟨scopeRen e fun _ _ => Nat.lt_succ_self _,renHead h.1 _,renNormal h.2 _⟩

theorem firstSub {x} (hx : Closed x) (n p) :
    sub (row n x) (atFirst n p) = sub (fun _ => x) p := by
  rw [atFirst,subRen]
  simp only [first hx]

theorem Separates.noReturn {n x} (sep : Separates (n+1) x) (hx : Closed x) :
    NoReturn x := by
  intro f a nf e
  have p : Input (n+1) (v n) := by simp [Input,Neutral,Head]
  have q := copied (p:=f ⬝ a) ⟨by simp [Head],nf⟩ n
  have eq := sep _ _ p q (originalRow.mpr (by rw [sub,first hx,firstSub hx]; exact e))
  cases eq

/-- If X returns to itself, first compare a with the application.
Cancel at marker one. The resulting equality now makes the second,
impossible comparison true at the probe X. -/
theorem SameX.noReturn {n c x} (h : SameX (n+2) c x)
    (hc : Markers (n+2) c) (hx : Closed x) : NoReturn x := by
  intro f a nf e
  have r := h.rigid hc hx
  let s : Env := fun i => x ⬝ c i
  have p : Input (n+2) (v (n+1)) := by simp [Input,Neutral,Head]
  have q := copied (p:=f ⬝ a) ⟨by simp [Head],nf⟩ (n+1)
  have z : x ⬝ c (n+1) ≈β sub s (atFirst (n+1) f) ⬝ sub s (atFirst (n+1) a) :=
    (h.read p q).mp (by rw [sub,first hx,firstSub hx]; exact e)
  have j := copied (p:=f) ⟨nf.1,nf.2.1⟩ (n+1)
  have l := (cancel r (neutral (s:=s) (fun _ => rigidApp r _) j.2) z).1
  have v2 : Input (n+2) (v n) := by simp [Input,Neutral,Head]
  have t : Input (n+2) (atFirst (n+1) f ⬝ c n) :=
    ⟨⟨j.1,bigger (hc.closed n (by omega)) _⟩,by simp [Head],j.2.1,j.2.2,hc.nf n (by omega)⟩
  have b := (h.read v2 t).mpr (by
    rw [sub,sub,fixed (hc.closed n (by omega))]
    exact l.app (.refl _))
  rw [sub,tail (by omega)] at b
  exact appVar (neutral (rowRigid r _) j.2) b.symm

theorem separates {x} (hx : Closed x) (r : Rigid x) (u : NoReturn x) (n) :
    Separates (n+1) x :=
  fun _ _ a b e => reflect hx r u a.1 b.1 a.2.2 b.2.2 (originalRow.mp e)

theorem reuse {n c x} (hc : Markers (n+1) c) (hx : Closed x)
    (r : Rigid x) (u : NoReturn x) : SameX (n+1) c x := by
  intro p q a b
  constructor
  · intro g
    rw [separates hx r u n _ _ a b g]
    exact .refl _
  · intro g
    have unary {t} (e : Input (n+1) t) : Input 1 (sub (tapped c) t) := by
      obtain ⟨j,_,l,k⟩ := (normalize e hc).2
      cases l
      exact ⟨j,k⟩
    have l := separates hx r u 0 _ _ (unary a) (unary b) ((codes hc a b x).mp g)
    have eq := injective a b hc ((normalize a hc).1.trans
      ((show normalized c p ≈β normalized c q by
        unfold normalized; rw [l]; exact .refl _).trans (normalize b hc).1.symm))
    rw [eq]
    exact .refl _

/-- The original solution and the raw encoded solution coincide at X
for all pairs iff the original equality at X is just literal equality. -/
theorem classification {n c x} (hc : Markers (n+2) c) (hx : Closed x) :
    (SameX (n+2) c x ↔ Separates (n+2) x) ∧
    (SameX (n+2) c x ↔ Rigid x ∧ NoReturn x) := by
  have a : SameX (n+2) c x ↔ Rigid x ∧ NoReturn x :=
    ⟨fun h => ⟨h.rigid hc hx,h.noReturn hc hx⟩,fun h => reuse hc hx h.1 h.2⟩
  exact ⟨a.trans ⟨fun h => separates hx h.1 h.2 _,fun h => ⟨h.rigid hx,h.noReturn hx⟩⟩,a⟩

end FrontierResearch.Reuse
