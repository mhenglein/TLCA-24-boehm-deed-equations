import FrontierResearch.Hierarchy.PointStamp

/-! Closed substitutions can hide an open inequality only if
the expressions themselves produce the distinguishing tags. -/
namespace FrontierResearch.Hierarchy.Permanent
open T Interpolate
local infixl:72 " ⬝ " => T.ap

def Stays (t p : T) := ∀ {i r}, Run i p r → Has t r
def Persistent (t p : T) := ∃ i q, Run i p q ∧ Stays t q
def Agrees (n : Nat) (p q t : T) := sub (put n t) p ≈β sub (put n t) q

variable {n i : Nat} {p q r t u : T}

theorem Persistent.move (h : Persistent t p) (e : p ≈β q) : Persistent t q := by
  obtain ⟨_,_,j,k⟩ := h
  obtain ⟨_,_,_,a,b⟩ := e
  obtain ⟨_,g,l⟩ := grid a j
  exact ⟨_,_,b.cat g,fun m => k (l.cat m)⟩

theorem Persistent.part (h : Persistent t p) (j : Has u t) : Persistent u p := by
  obtain ⟨_,_,g,k⟩ := h
  exact ⟨_,_,g,fun m => j.trans (k m)⟩

theorem Persistent.inst (h : Persistent t p) (c : Closed t) (f : Frozen u) (n) :
    Persistent t (sub (put n u) p) := by
  obtain ⟨_,_,g,k⟩ := h
  refine ⟨_,_,g.inst _,?_⟩
  intro i r j
  obtain ⟨_,e,rfl⟩ := f.lift j
  exact (k e).inst c _

theorem recover (h : Persistent t (sub (put n u) p)) (f : Frozen u)
    (a : ¬ Has t u) (b : ¬ Has u t) : Persistent t p := by
  obtain ⟨_,_,g,k⟩ := h
  obtain ⟨_,e,rfl⟩ := f.lift g
  exact ⟨_,_,e,fun m => reflect f.closed a b (k (m.inst _))⟩

theorem avoiding (h : ¬ Persistent t p) (j : Run i p q) :
    ∃ k r, Run k q r ∧ ¬ Has t r := by
  apply Classical.byContradiction
  intro e
  apply h
  refine ⟨_,_,j,?_⟩
  intro k r l
  apply Classical.byContradiction
  intro a
  exact e ⟨_,_,l,a⟩

theorem oneSide (f : Frozen t) (d : ¬ p ≈β q) (e : Agrees n p q t) :
    Persistent t p ∨ Persistent t q := by
  apply Classical.or_iff_not_imp_left.mpr
  intro l
  apply Classical.byContradiction
  intro r
  obtain ⟨_,_,_,a,b⟩ := e
  obtain ⟨_,g,rfl⟩ := f.lift a
  obtain ⟨_,h,j⟩ := f.lift b
  obtain ⟨_,_,w,o⟩ := avoiding l g
  have z := w.inst (put n t)
  rw [← j] at z
  obtain ⟨_,k,y⟩ := f.lift z
  have orient := Stamp.orient f.closed o y.symm
  obtain ⟨_,_,s,v⟩ := avoiding r (h.cat k)
  obtain ⟨_,m,x⟩ := orient.run f.closed f.rigid s
  apply d
  rw [← x.clear f v] at s
  exact ⟨_,_,_,(g.cat w).cat m,(h.cat k).cat s⟩

theorem both (f : Frozen t) (g : Frozen u) (a : ¬ Has t u) (b : ¬ Has u t)
    (d : ¬ p ≈β q) (e : Agrees n p q t) (j : Agrees n p q u) :
    Persistent t p ∧ Persistent t q := by
  rcases oneSide f d e with l | r
  · exact ⟨l,recover ((l.inst f.closed g n).move j) g a b⟩
  · exact ⟨recover ((r.inst f.closed g n).move (Conv.symm j)) g a b,r⟩

/-- Full β disagreement tested only on Ω applied to closed normal terms. -/
def Tags (n : Nat) (p q : T) :=
  ∀ t, Closed t → Normal t → Agrees n p q (loop ⬝ t)

def Generates (p : T) := ∀ t, Closed t → Normal t → Persistent (loop ⬝ t) p

theorem allTags (d : ¬ p ≈β q) (e : Tags n p q) : Generates p ∧ Generates q := by
  have gen (t) (c : Closed t) (a : Normal t) :
      Persistent (loop ⬝ t) p ∧ Persistent (loop ⬝ t) q := by
    obtain ⟨u,b,l,k⟩ : ∃ u, t ≠ u ∧ Closed u ∧ Normal u := by
      by_cases g : t = lam (v 0)
      · exact ⟨lam (lam (v 0)),by simp [g],by simp [Closed],by simp⟩
      · exact ⟨lam (v 0),g,by simp [Closed],by simp⟩
    exact both (frozenLoop.arg c a) (frozenLoop.arg l k)
      (unrelated b k) (unrelated b.symm a) d (e t c a) (e u l k)
  exact ⟨fun t c a => (gen t c a).1,fun t c a => (gen t c a).2⟩

end FrontierResearch.Hierarchy.Permanent
