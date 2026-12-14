import FrontierResearch.Hierarchy.PointLoad

/-! Every assignment satisfying the law with at least k lambdas
at the specified letter supplies a model of the same closed code.
The meanings need not be closed. -/
namespace FrontierResearch.Hierarchy.Slide
open T Trace Layer
open OpenLaw (ticket)
local infixl:72 " ⬝ " => T.ap

variable {b : Law} {σ : Env} {p q : T} {k : Nat}

theorem Law.congr (b : Law) (o : Exposes b.k (σ b.n)) (p) :
    sub (b.row σ) p ≈β sub σ p := by
  obtain ⟨_,s⟩ := Diagram.finiteScope p
  apply subCongr s
  intro i _
  by_cases h : i = b.n
  · subst i
    rw [row,intended,if_pos rfl]
    exact exposesTitle o
  · rw [row,intended,if_neg h]; exact .refl _

theorem Law.moves (o : Exposes b.k (σ b.n)) (h : b.holds σ) : b.holds (b.row σ) :=
  (b.congr o _).trans (h.trans (b.congr o _).symm)

def model (o : Exposes b.k (σ b.n)) (h : b.holds σ) : Model where
  code := b.make
  env := σ
  sem := {
    y := ticket (σ b.n)
    entry := plain
    left := constant (sub (b.row σ) (table b.k b.q))
    right := constant (sub (b.row σ) (table b.k b.p))
    suffix := shifted (b.extra.map (sub (b.row σ)))
    slide := fun g => shiftArgs g _
    inj := id
    turn := by
      intro d t e
      refine ⟨_,.refl _,(turnAt o (Law.moves o h) d).trans ?_⟩
      exact runCongr ((Conv.refl _).app e) (.refl _)
  }

theorem interpreted (o : Exposes b.k (σ b.n)) (h : b.holds σ) :
    Interprets (model o h) b.n := ⟨rfl,rfl⟩

theorem tableNormal {a : Env} (h : Normal (feed k p a)) : Normal (table k a) := by
  suffices ∀ t, Neutral t → Normal (feed k t (fun i => wk (a i))) by
    exact this (v 0) ⟨by simp [Head],trivial⟩
  induction k generalizing p with
  | zero => exact fun _ j => j.2
  | succ k ih =>
    have z (a : Env) (t) (g : Normal (feed k t a)) : Normal t := by
      clear h ih
      induction k generalizing t with
      | zero => exact g
      | succ _ ih => exact (ih _ g).2.1
    intro t a
    exact ih h _ ⟨by simp [Head],a.1,a.2,renNormal (z _ _ h).2.2 _⟩

theorem normStart {l : Stack} (h : Normal (run p l)) :
    Normal p ∧ ∀ t ∈ l, Normal t := by
  induction l generalizing p with
  | nil => exact ⟨h,by simp⟩
  | cons t l ih =>
    obtain ⟨j,e⟩ := ih h
    exact ⟨j.2.1,fun u g => by
      rcases List.mem_cons.mp g with rfl|w
      · exact j.2.2
      · exact e _ w⟩

theorem valid (o : Exposes b.k (σ b.n)) (h : b.holds σ)
    (l : Normal b.firstSide) (r : Normal b.secondSide) : Valid (model o h) := by
  have g := interpreted o h
  have ⟨y,j⟩ := normStart (p:=feed b.k (v b.n) b.q) (l:=b.extra) r
  constructor
  · intro e d _ _ _
    exact ⟨_,g.body b.k e d (tableNormal y),.refl _⟩
  · intro e d _ _ _
    exact ⟨_,g.body b.k e d (tableNormal (p:=v b.n) (a:=b.p) (k:=b.k) l),.refl _⟩
  · intro e d
    suffices ∀ t : Stack, (∀ i ∈ t, Normal i) → Payable (model o h) e d
        ((t.map (quoteBody b.n b.k)).map (fun f => f (key b.make) ident))
        (shifted (t.map (sub (b.row σ))) d) from this b.extra j
    intro t
    induction t with
    | nil => exact fun _ => .nil
    | cons p t ih =>
      intro f
      exact .cons ⟨_,g.body b.k e d (f p (.head _)),.refl _⟩
        (ih (fun _ j => f _ (.tail _ j)))

theorem Law.reflect (o : Exposes b.k (σ b.n)) (h : b.holds σ)
    (l : Normal b.firstSide) (r : Normal b.secondSide) (s : Normal p) (t : Normal q)
    (e : sub b.closedRow p ≈β sub b.closedRow q) : sub σ p ≈β sub σ q := by
  have g := interpreted o h
  have z := Read.reflect (valid o h l r) (g.body b.k (fun _ => true) 0 s) (g.body b.k _ 0 t) e
  rw [overZero,overZero] at z
  exact (b.congr o _).symm.trans (z.trans (b.congr o _))

end FrontierResearch.Hierarchy.Slide
