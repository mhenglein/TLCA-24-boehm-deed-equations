import FrontierResearch.Hierarchy.PointStock

/-! If every fixed term with an offending presentation also has one
at a different tag, follow the occurrence in the original presentation.
The second presentation need not be smaller. -/
namespace FrontierResearch.Hierarchy.Stock
open T Rows
local infixl:72 " ⬝ " => T.ap

inductive Face (R : T → Prop) (b : T) : T → Prop where
  | token : Face R b b
  | name (i) : Face R b (v i)
  | app {n j k p q u v} : Rigid p → View R b n j p u → View R b n k q v →
      Face R b (p ⬝ q)
  | abs {n j p u} : View R b n j p u → Face R b (lam p)

def Alternative (R : T → Prop) (a : T) :=
  ∀ s, R s → Occurrence R a s → ∃ b, Atom b ∧ ¬ a ≈β b ∧ Occurrence R b s

variable {R : T → Prop} {a b p q s u w : T} {n m : Nat} {j k : Bool}

theorem View.face (h : View R b m k q w) : Face R b q ∨ (R q ∧ k = false) := by
  cases h with
  | base e => exact .inr ⟨e,rfl⟩
  | token => exact .inl .token
  | localName => exact .inl (.name _)
  | app r l f => exact .inl (.app r l f)
  | abs e => exact .inl (.abs e)

theorem unfoldFace (g : Alternative R a) (h : View R a n true p u)
    (t : Atom b) (ne : ¬ a ≈β b) (v : View R b m k q w) (e : p ≈β q) :
    ∃ b', Atom b' ∧ ¬ a ≈β b' ∧ ∃ q', Face R b' q' ∧ p ≈β q' := by
  rcases v.face with d | ⟨r,_⟩
  · exact ⟨b,t,ne,_,d,e⟩
  obtain ⟨y,i,l,_,_,_,h',z⟩ := g q r ⟨_,_,_,h,e.symm⟩
  rcases h'.face with d | ⟨_,j⟩
  · exact ⟨y,i,l,_,d,e.trans z⟩
  · contradiction

theorem View.conflict (t : Atom a) (g : Alternative R a)
    (h : View R a n j p u) (tagged : j = true)
    (k' : Atom b) (ne : ¬ a ≈β b) (v : View R b m k q w) (e : p ≈β q) : False := by
  induction h generalizing b m k q w with
  | base | localName => contradiction
  | token i =>
    obtain ⟨b,r,d,q,f,s⟩ := unfoldFace g (.token i) k' ne v e
    cases f with
    | token => exact d s
    | name => exact Reuse.closedVar t.closed t.rigid s
    | app j => exact t.apart j s
    | abs => exact t.rigid _ s
  | app r l f ih it =>
    have p := View.app r l f
    rw [tagged] at p
    obtain ⟨b,t',d,q,j,s⟩ := unfoldFace g p k' ne v e
    cases j with
    | token => exact t'.apart r s.symm
    | name => exact Reuse.appVar r s
    | abs => exact rigidApp r _ _ s
    | app r' a' b' =>
      obtain ⟨x,y⟩ := cancel r r' s
      rcases Bool.or_eq_true_iff.mp tagged with h|h
      · exact ih h t' d a' x
      · exact it h t' d b' y
  | abs l ih =>
    have p := View.abs l
    rw [tagged] at p
    obtain ⟨b,t',d,q,j,s⟩ := unfoldFace g p k' ne v e
    cases j with
    | token => exact t'.rigid _ s.symm
    | name => exact rigidVar _ _ s.symm
    | app r => exact rigidApp r _ _ s.symm
    | abs y => exact ih tagged t' d y ((wrap_iff 1 _ _).mp s)

theorem Alternative.safe (t : Atom a) (g : Alternative R a) : Safe R a := by
  intro s c j
  obtain ⟨b,k,ne,_,_,_,v,e⟩ := g s c j
  obtain ⟨_,_,_,h,f⟩ := j
  exact h.conflict t g rfl k ne v (f.symm.trans e)

end FrontierResearch.Hierarchy.Stock
