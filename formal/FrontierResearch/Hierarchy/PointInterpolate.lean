import FrontierResearch.Hierarchy.PointLift

/-! If L and R agree at w = z I T, their open values can be
presented by two templates having a common specialization at
w = z I S for every S. The templates use a new slot for S. -/
namespace FrontierResearch.Hierarchy.Interpolate
open T Rows Trace Plotkin Layer
local infixl:72 " ⬝ " => T.ap

/-- Slots above n locals, in de Bruijn order, are w,z,b,S.
References T may involve b. -/
def fillRef (n t) := put (n+3) (over (n+2) t)
def fresh (n : Nat) := v (n+1) ⬝ ident ⬝ v (n+3)

def Align (n : Nat) (t p q) :=
  ∃ f g, Scope (n+4) f ∧ Scope (n+4) g ∧
    sub (fillRef n t) f ≈β p ∧ sub (fillRef n t) g ≈β q ∧
    ∀ u, sub (env n u) (sub (fillRef n u) f) = sub (env n u) (sub (fillRef n u) g)

variable {n i : Nat} {p q r s t u : T}

theorem fillExt (n t) : ext (fillRef n t) = fillRef (n+1) t := by
  rw [fillRef,putExt,overSucc]
  rfl

theorem fillFresh (n t) : sub (fillRef n t) (fresh n) = plug n t := by
  simp [fresh,fillRef,plug,put,ident,ext]

theorem fillVar (n t) : sub (fillRef n t) (v n) = v n := by
  simp [fillRef,put]

theorem envPlug (n t) : sub (env n t) (plug n t) = plug n t := by
  have e : Above (n+2) (n+2) (env n t) := by
    intro i
    rw [env,put,if_neg (by omega)]
  unfold plug
  rw [sub,sub,sub,subOver e,fixed (show Closed ident by simp [Closed,ident])]
  simp [env,put]

theorem Align.symm (h : Align n t p q) : Align n t q p := by
  obtain ⟨f,g,h,j,a,b,c⟩ := h
  exact ⟨g,f,j,h,b,a,fun u => (c u).symm⟩

theorem atName (t) (i : Nat) (h : i < n+3) : Align n t (v i) (v i) := by
  have c : i < n+4 := by omega
  have e : sub (fillRef n t) (v i) = v i := by
    rw [sub,fillRef,put,if_neg (by omega)]
  have r : sub (fillRef n t) (v i) ≈β v i := by rw [e]; exact .refl _
  exact ⟨v i,v i,c,c,r,r,fun _ => rfl⟩

theorem hole (e : t ≈β u) (h : Image t n p (plug n u)) : Align n t (v n) p := by
  rcases h.atPlug with rfl | rfl
  · exact atName t _ (by omega)
  refine ⟨v n,fresh n,by simp,by simp [fresh,ident],?_,?_,?_⟩
  · rw [fillVar]; exact .refl _
  · rw [fillFresh]
    exact (Conv.refl _).app (e.map (over _) (fun g => g.rename _))
  · intro z
    rw [fillVar,fillFresh,envPlug,sub,env,put,if_pos rfl]

theorem Align.app (a : Align n t p q) (b : Align n t r s) :
    Align n t (p ⬝ r) (q ⬝ s) := by
  obtain ⟨f,g,cf,cg,x,y,e⟩ := a
  obtain ⟨l,m,cl,cm,u,v,d⟩ := b
  exact ⟨f ⬝ l,g ⬝ m,⟨cf,cl⟩,⟨cg,cm⟩,x.app u,y.app v,
    fun z => by simp only [sub,e z,d z]⟩

theorem Align.abs (a : Align (n+1) t p q) : Align n t (lam p) (lam q) := by
  obtain ⟨f,g,cf,cg,x,y,e⟩ := a
  refine ⟨lam f,lam g,cf,cg,?_,?_,?_⟩
  · rw [sub,fillExt]; exact x.abs
  · rw [sub,fillExt]; exact y.abs
  · intro z; simp only [sub,fillExt,envExt,e z]

theorem align (a : Image t n p r) (b : Image t n q r)
    (cp : Scope (n+3) p) (cq : Scope (n+3) q) : Align n t p q := by
  induction a generalizing q with
  | name _ =>
    cases b with
    | name _ => exact atName t _ cp
  | abs _ ih =>
    cases b with
    | abs h => exact (ih h cp cq).abs
  | app f u l j =>
    generalize e : _ ⬝ _ = r at b
    cases b with
    | app a b =>
      cases e
      exact (l a cp.1 cq.1).app (j b cp.2 cq.2)
    | name | abs => contradiction
    | hole h =>
      have d := Image.app f u
      rw [e] at d
      exact (hole h d).symm
  | hole h => exact hole h b

theorem common (cp : Scope (n+3) p) (cq : Scope (n+3) q)
    (e : sub (env n t) p ≈β sub (env n t) q) : Align n t p q := by
  obtain ⟨_,_,_,x,y⟩ := e
  obtain ⟨l,rl,gl⟩ := (start ..).run x
  obtain ⟨r,rr,gr⟩ := (start ..).run y
  obtain ⟨f,g,cf,cg,a,b,h⟩ := align gl gr (runScope cp rl) (runScope cq rr)
  exact ⟨f,g,cf,cg,a.trans rl.conv.symm,b.trans rr.conv.symm,h⟩

def Change (n : Nat) (t u p) := ∃ f, Scope (n+4) f ∧
    sub (fillRef n t) f ≈β p ∧ ¬ sub (fillRef n u) f ≈β p

theorem change (cp : Scope (n+3) p) (cq : Scope (n+3) q)
    (e : sub (env n t) p ≈β sub (env n t) q)
    (ne : ¬ sub (env n u) p ≈β sub (env n u) q) : Change n t u p ∨ Change n t u q := by
  obtain ⟨f,g,cf,cg,a,b,h⟩ := common cp cq e
  by_cases l : sub (fillRef n u) f ≈β p
  · refine .inr ⟨g,cg,b,fun r => ne ?_⟩
    have d := l.inst (env n u)
    rw [h u] at d
    exact d.symm.trans (r.inst _)
  · exact .inl ⟨f,cf,a,l⟩

theorem wrapChange (h : Change 0 t u p) :
    ∃ f, Scope 2 f ∧ sub (put 1 t) f ≈β wrap 2 p ∧ ¬ sub (put 1 u) f ≈β wrap 2 p := by
  obtain ⟨f,c,a,b⟩ := h
  have eq (z) : sub (put 1 z) (wrap 2 f) = wrap 2 (sub (fillRef 0 z) f) := by
    simp only [wrap,sub,putExt,fillRef,Nat.zero_add,overTwo]
  refine ⟨wrap 2 f,c,?_⟩
  rw [eq,eq,wrap_iff,wrap_iff]
  exact ⟨a,b⟩

end FrontierResearch.Hierarchy.Interpolate
