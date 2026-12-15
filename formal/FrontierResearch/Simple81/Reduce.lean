import FrontierResearch.Simple81.Unique

/-! Parallel β-reduction preserves every reading, including reductions
under the binder of a partially unfolded box. -/
namespace FrontierResearch.Simple81
open T Trace Plotkin
local infixl:72 " ⬝ " => T.ap

variable {Γ : Ctx} {b p q x y : T} {k : Kind}

theorem Read.fields (h : Read Γ b .obj (T.lam p) x) :
    ∃ r g y, p = v 0 ⬝ wk r ⬝ wk g ∧ Read Γ b .data r x ∧
      Read Γ b .fn g y ∧ y ≈β eta x := by
  cases h with | pair a j e => exact ⟨_,_,_,rfl,a,j,e⟩

theorem Read.expanded (h : Read Γ b .small p x) :
    Read Γ b .obj (T.lam (Plotkin.pair (v 0) (T.lam (Simple81.box (v 1 ⬝ Simple81.raw (v 0))))) ⬝ p)
      (ident ⬝ x) :=
  .supply (.pair (.data (.name 0 rfl))
    (.fn (.box (.ap (.name 1 rfl) (.raw (.name 0 rfl))))) (.refl _)) h

theorem dispatchNormal : Normal dispatch := by
  simp [dispatch,raw,konst,Head]

theorem Read.move (a : Read Γ b k p x) (h : Par p q) :
    ∃ y, Read Γ b k q y ∧ x ≈β y := by
  induction a generalizing q with
  | name i e =>
    cases h
    exact ⟨_,.name _ e,.refl _⟩
  | token =>
    rw [loopStill h]
    exact ⟨_,.token,.refl _⟩
  | ap _ _ l r =>
    cases h with
    | app f u =>
      obtain ⟨_,a,c⟩ := l f
      obtain ⟨_,d,e⟩ := r u
      exact ⟨_,.ap a d,c.app e⟩
    | beta f u =>
      obtain ⟨_,a,c⟩ := l (.abs f)
      obtain ⟨_,d,e⟩ := r u
      cases a with
      | abs j => exact ⟨_,j.plug d,(c.app e).trans (beta ..)⟩
  | abs _ ih =>
    cases h with
    | abs f =>
      obtain ⟨_,a,c⟩ := ih f
      exact ⟨_,.abs a,c.abs⟩
  | data _ ih =>
    obtain ⟨_,a,c⟩ := ih h
    exact ⟨_,.data a,c⟩
  | lam _ ih =>
    cases h with
    | abs f =>
      obtain ⟨_,a,c⟩ := ih f
      exact ⟨_,.lam a,c.abs⟩
  | raw _ ih =>
    cases h with
    | app f u =>
      obtain ⟨_,a,c⟩ := ih f
      rw [still (by simp [konst]) u]
      exact ⟨_,.raw a,c⟩
    | beta f u =>
      obtain ⟨_,a,c⟩ := ih (.abs f)
      obtain ⟨_,_,_,rfl,j,d,_⟩ := a.fields
      rw [still (by simp [konst]) u]
      simp only [sub,one,dropWk]
      exact ⟨_,.pick j d,c⟩
  | pick _ _ l r =>
    cases h with
    | app f u =>
      obtain ⟨_,g,_⟩ := r u
      cases f with
      | app j z =>
        obtain ⟨_,a,c⟩ := l z
        rw [still (by simp [konst]) j]
        exact ⟨_,.pick a g,c⟩
      | beta j z =>
        obtain ⟨_,a,c⟩ := l z
        rw [still (by simp) j]
        exact ⟨_,.keep a g,c⟩
  | keep _ _ l r =>
    cases h with
    | app f u =>
      cases f with
      | abs j =>
        obtain ⟨_,e,rfl⟩ := unren j
        obtain ⟨_,a,c⟩ := l e
        obtain ⟨_,g,_⟩ := r u
        exact ⟨_,.keep a g,c⟩
    | beta f _ =>
      obtain ⟨_,e,rfl⟩ := unren f
      rw [dropWk]
      exact l e
  | run _ _ l r =>
    cases h with
    | app f u =>
      obtain ⟨_,a,c⟩ := l f
      obtain ⟨_,d,e⟩ := r u
      exact ⟨_,.run a d,c.app e⟩
    | beta f u =>
      obtain ⟨_,a,c⟩ := l (.abs f)
      obtain ⟨_,d,e⟩ := r u
      cases a with
      | fn j => exact ⟨_,j.plug d,(c.app e).trans (beta ..)⟩
  | pair _ _ eq l r =>
    cases h with
    | abs h =>
      cases h with
      | app h g =>
        cases h with
        | app a t =>
          cases a
          obtain ⟨_,e,rfl⟩ := unren t
          obtain ⟨_,d,rfl⟩ := unren g
          obtain ⟨_,j,c⟩ := l e
          obtain ⟨_,k,f⟩ := r d
          exact ⟨_,.pair j k (f.symm.trans (eq.trans (etaCongr c))),c⟩
  | box _ ih =>
    cases h with
    | app f u =>
      obtain ⟨_,a,c⟩ := ih u
      cases f with
      | app d e =>
        rw [still dispatchNormal d,still dispatchNormal e]
        exact ⟨_,.box a,c⟩
      | beta d e =>
        rw [still (by simp [Simple81.raw,konst,Head]) d,still dispatchNormal e]
        exact ⟨_,a.expanded,c.trans (beta (v 0) _).symm⟩
  | supply _ _ l r =>
    cases h with
    | app f u =>
      cases f with
      | abs j =>
        obtain ⟨_,a,c⟩ := l j
        obtain ⟨_,d,e⟩ := r u
        exact ⟨_,.supply a d,c.abs.app e⟩
    | beta f u =>
      obtain ⟨_,a,c⟩ := l f
      obtain ⟨_,d,e⟩ := r u
      exact ⟨_,a.plug d,(c.abs.app e).trans (beta ..)⟩
  | fn _ ih =>
    cases h with
    | abs f =>
      obtain ⟨_,a,c⟩ := ih f
      exact ⟨_,.fn a,c.abs⟩
  | method _ ih =>
    cases h with
    | app f u =>
      obtain ⟨_,a,c⟩ := ih f
      rw [still (by simp [second]) u]
      exact ⟨_,.method a,etaCongr c⟩
    | beta f u =>
      obtain ⟨_,a,c⟩ := ih (.abs f)
      obtain ⟨_,_,_,rfl,j,d,e⟩ := a.fields
      rw [still (by simp [second]) u]
      simp only [sub,one,dropWk]
      exact ⟨_,.skip j d,(etaCongr c).trans e.symm⟩
  | skip _ _ l r =>
    cases h with
    | app f u =>
      obtain ⟨_,g,c⟩ := r u
      cases f with
      | app j z =>
        obtain ⟨_,a,_⟩ := l z
        rw [still (by simp [second]) j]
        exact ⟨_,.skip a g,c⟩
      | beta j _ =>
        rw [still (by simp) j]
        exact ⟨_,.take g,c⟩
  | take _ ih =>
    cases h with
    | app f u =>
      obtain ⟨_,a,c⟩ := ih u
      rw [still (by simp [ident]) f]
      exact ⟨_,.take a,c⟩
    | beta f u =>
      cases f
      exact ih u

theorem Read.moves {n} (a : Read Γ b k p x) (h : Run n p q) :
    ∃ y, Read Γ b k q y ∧ x ≈β y := by
  induction h generalizing x with
  | nil => exact ⟨_,a,.refl _⟩
  | step h _ ih =>
    obtain ⟨_,d,e⟩ := a.move h
    obtain ⟨_,j,c⟩ := ih d
    exact ⟨_,j,e.trans c⟩

theorem Read.reflect (a : Read Γ b k p x) (d : Read Γ b k q y)
    (h : p ≈β q) : x ≈β y := by
  obtain ⟨_,_,_,l,r⟩ := h
  obtain ⟨_,i,c⟩ := a.moves l
  obtain ⟨_,j,e⟩ := d.moves r
  exact c.trans ((i.unique j).trans e.symm)

end FrontierResearch.Simple81
