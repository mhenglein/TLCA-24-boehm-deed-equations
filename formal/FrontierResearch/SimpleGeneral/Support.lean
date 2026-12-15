import FrontierResearch.SimpleGeneral.Displays

/-! A display with a closed representative still has one after the split.
Compare it with itself after closing the free names by Ω. -/
namespace FrontierResearch.SimpleGeneral
open T Trace Rows Plotkin Hierarchy
local infixl:72 " ⬝ " => T.ap

variable {d : Reader} {i j n : Nat} {p q : T} {σ : Env}

theorem Mark.subRigid (a : Mark d i p q) (h : Head p) (f : ∀ j, Rigid (σ j)) :
    Rigid (sub σ p) := by
  induction a generalizing σ with
  | name => exact f _
  | signal | use => exact rigidApp (f _) _
  | abs => exact (h _ rfl).elim
  | app _ l _ ih => exact rigidApp (ih l f) _
  | node => rw [subCall]; exact d.rigid _ _ _ _

def Closing (n : Nat) (σ : Env) :=
  ∀ j, (j < n ∧ σ j = v j) ∨ σ j = loop

theorem Closing.rigid (h : Closing n σ) (j) : Rigid (σ j) := by
  rcases h j with ⟨_,g⟩ | g
  · rw [g]; exact rigidVar _
  · rw [g]; exact rigidLoop

theorem Closing.more (h : Closing n σ) : Closing (n+1) (ext σ) := by
  intro j
  cases j with
  | zero => exact .inl ⟨Nat.zero_lt_succ _,rfl⟩
  | succ j =>
    rcases h j with ⟨l,g⟩ | g
    · exact .inl ⟨Nat.succ_lt_succ l,by rw [ext,g]; rfl⟩
    · exact .inr (by rw [ext,g,fixedRen (tagClosed 0).1])

theorem Closing.localName (h : Closing n σ) (e : v j ≈β σ j) : j < n := by
  rcases h j with ⟨l,_⟩ | g
  · exact l
  · rw [g] at e
    exact (Reuse.closedVar (tagClosed 0).1 rigidLoop e.symm).elim

theorem Mark.support (a : Mark d i p q) (b : n ≤ i) (c : Closing n σ)
    (e : p ≈β sub σ p) : Scope n q := by
  induction a generalizing n σ with
  | name => exact c.localName e
  | signal | use =>
    have t := c.localName (cancel (rigidVar _) (c.rigid _) e).1
    exact (Nat.not_lt_of_le b t).elim
  | abs _ ih => exact ih (Nat.succ_le_succ b) c.more ((wrap_iff 1 _ _).mp e)
  | app f l _ left right =>
    obtain ⟨x,y⟩ := cancel (f.rigid l) (f.subRigid l c.rigid) e
    exact ⟨left b c x,right b c y⟩
  | node _ _ _ t j k p u =>
    rw [subCall] at e
    obtain ⟨l,r,s,g⟩ := d.compare e
    refine ⟨⟨⟨⟨bigger d.cx _,j b c l⟩,k b c r⟩,p b c s⟩,?_⟩
    rcases g with f | ⟨_,⟨f,_⟩ | ⟨f,_⟩⟩
    · exact u b c f
    · rw [(t.eqI f).2]; simp [ident]
    · rw [(t.eqL f).2]; simp [ident]

theorem Mark.ground (a : Mark d i p q) (g : Ground p) : Ground q := by
  obtain ⟨z,h,l⟩ := g
  have e := l.inst (fun _ => loop)
  rw [fixed h] at e
  exact ⟨q,a.support (Nat.zero_le _) (fun _ => .inr rfl) (l.trans e.symm),.refl _⟩

end FrontierResearch.SimpleGeneral
