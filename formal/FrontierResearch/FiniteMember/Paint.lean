import FrontierResearch.FiniteMember.Conserve

/-! Interpret the ordinary painted histories on a row of packets.
Diagram.Copy still computes the same labels, independently of the mark.
Only applications will be sampled by the dispatcher. -/
namespace FrontierResearch.FiniteMember
open T Budget Trace Commands Diagram Observe Plotkin
local infixl:72 " ⬝ " => T.ap

def inputs (n j : Nat) (σ : Env) : Env := fun i => packet n (flag j i) (σ i)

theorem closedInputs {n σ} (cl : ∀ i, Scope n (σ i)) (j i) :
    Closed (inputs n j σ i) := packetClosed (cl i) _

/-- If the source is an application and its collapsed value a single
label, the mark is gone. No such promise is needed on a local spine. -/
structure Painted (c : Context) (d : Nat) (p t : T) (u : Piece) : Prop where
  scope : Scope d u.2
  literal : u.1 = 0 → Track c d .term u.2 (unit t) 0 ∧ (Head p → Passive u.2 ∧ Local d t)
  data : u.1 ≠ 0 → ∃ k, Track c d .datum u.2 (unit t) k ∧
    (∀ f x, p = ap f x → ∀ i, t = v i → k = 0)

variable {c : Context} {d : Nat} {p t : T} {u : Piece}

theorem Painted.term (h : Painted c d p t u) :
    ∃ k, Track c d .term (expose c.abc u) (unit t) k := by
  rw [shown]
  split
  · exact ⟨_,(h.literal ‹_›).1⟩
  · obtain ⟨k,a,_⟩ := h.data ‹_›
    exact ⟨k,.w (.init a)⟩

theorem Painted.openScope (h : Painted c d p t u) : Scope d (expose c.abc u) := by
  rw [shown]
  split
  · exact h.scope
  · exact askScoped (by decide) (stampScope _ h.scope) (Nat.zero_lt_succ _)

theorem decoratedVar (σ : Env) (cl : ∀ i, Scope c.residual (σ i)) (j i d) :
    Painted c d (v i) (copyVar σ d i) (canvas c.abc 0 (inputs c.residual j σ) (v i) d) := by
  rw [canvas,paint,copyVar]
  by_cases h : i < d
  · rw [if_pos h,if_pos h]
    exact ⟨h,fun _ => ⟨.var h,fun _ => ⟨trivial,_,h,rfl⟩⟩,fun bad => (bad rfl).elim⟩
  · rw [if_neg h,if_neg h]
    exact ⟨⟨bigger (tagClosed _) _,bigger (closedInputs cl j (i-d)) _⟩,
      by intro bad; contradiction,fun _ =>
        ⟨flag j (i-d),.atom (cl _) (.refl _),by intros; contradiction⟩⟩

theorem Painted.app {q y w z} (h : Painted c d p t u) (j : Painted c d q y w)
    (hp : Head p) (ok : Apply d t y z) :
    Painted c d (p ⬝ q) z (extendPiece (start c.abc.source) (c.abc.num 0) u w) := by
  obtain ⟨_,arg⟩ := j.term
  unfold extendPiece
  split
  · obtain ⟨a,b⟩ := h.literal ‹_›
    obtain ⟨l,k,i,o⟩ := b hp
    have ordinary : ∀ n, t = v n → d ≤ n → Local d y := by
      rintro n rfl e
      change k = n at o
      omega
    rw [ok.unique (.keep ordinary)]
    exact ⟨⟨h.scope,j.openScope⟩,fun _ => ⟨.app l a arg,
      fun _ => ⟨l,k,i,.inl o⟩⟩,fun bad => (bad rfl).elim⟩
  · obtain ⟨_,a,_⟩ := h.data ‹_›
    refine ⟨⟨⟨bigger (tagClosed _) _,stampScope _ h.scope⟩,j.openScope⟩,
      by intro bad; contradiction,fun _ => ⟨_,.key (.init a) arg ok,?_⟩⟩
    intro _ _ _ i e
    rw [e]; rfl

theorem decorate (σ : Env) (cl : ∀ i, Scope c.residual (σ i)) (j)
    {p} (h : Normal p) (e : EtaFree p) (d) :
    ∃ t, Copy σ d p t ∧ Painted c d p t (canvas c.abc 0 (inputs c.residual j σ) p d) := by
  induction p generalizing d with
  | v i => exact ⟨_,variableCopy _ _ _,decoratedVar σ cl j _ _⟩
  | lam p l =>
    obtain ⟨_,a,b⟩ := l h e.1 (d+1)
    obtain ⟨_,arg⟩ := b.term
    have g := abstractionCopy e a
    exact ⟨_,g,b.openScope,fun _ => ⟨.abs g.clean arg,fun bad => (bad _ rfl).elim⟩,
      fun bad => (bad rfl).elim⟩
  | ap p q l m =>
    obtain ⟨_,a,b⟩ := l h.2.1 e.1 d
    obtain ⟨_,i,k⟩ := m h.2.2 e.2 d
    obtain ⟨_,r,w⟩ := applicationCopy h.1 a i
    exact ⟨_,r,b.app k h.1 w⟩

def Compound (p : T) := Neutral p ∧ EtaFree p ∧ ∃ f x, p = ap f x

theorem zeroAtRoot {σ : Env} (cl : ∀ i, Scope c.residual (σ i)) (j)
    {p} (h : Compound p) :
    let u := canvas c.abc 0 (inputs c.residual j σ) p 0
    u.1 ≠ 0 ∧ ∀ d, Track c d .datum u.2 (unit (label d (name (sub σ p)))) 0 := by
  obtain ⟨_,a,b⟩ := decorate σ cl j h.1.2 h.2.1 0
  have mode : (canvas c.abc 0 (inputs c.residual j σ) p 0).1 ≠ 0 := by
    intro g
    obtain ⟨_,lt,_⟩ := ((b.literal g).2 h.1.1).2
    omega
  refine ⟨mode,fun d => ?_⟩
  obtain ⟨k,data,clear⟩ := b.data mode
  obtain ⟨f,x,app⟩ := h.2.2
  have root := rootValue h.1 a
  have emb : Emb 0 d (· + d) := ⟨by intros; omega,fun _ => rfl⟩
  have z := data.rename emb
  rw [fixedRen b.scope,clear f x app _ root,root] at z
  exact z

end FrontierResearch.FiniteMember
