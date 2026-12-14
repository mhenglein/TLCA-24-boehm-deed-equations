import FrontierResearch.Hierarchy.PointParam

/-! Weigh a snapshot relative to fixed β-classes of streams. Each
occurrence can have its own representatives of both classes. -/
namespace FrontierResearch.Hierarchy.Enumerable
open T Budget Trace Diagram Observe Realizers
local infixl:72 " ⬝ " => T.ap

theorem split {i j w l r x z u} (hj : j < 4) (e : Step w (ask j i l r x z) u) :
    ∃ a b y t, Step w l a ∧ Step w r b ∧ Step w x y ∧ Step w z t ∧
      (u = ask j i a b y t ∨ (w = true ∧ Path 0 u (answer j i a b y t))) := by
  unfold ask cmd at e
  cases e with
  | app k v =>
    rw [still (p:=ident) trivial v.par]
    cases k with
    | app k ht =>
      cases k with
      | app k hy =>
        cases k with
        | app k hb =>
          cases k with
          | app k ha =>
            cases k with
            | app k hi =>
              rw [still (numNormal _) hi.par]
              cases k with
              | app k hs =>
                rw [still ((selectors 4).nf _ hj) hs.par]
                refine ⟨_,_,_,_,ha,hb,hy,ht,?_⟩
                rcases opened k with rfl|⟨rfl,path⟩
                · exact .inl rfl
                · exact .inr ⟨rfl,((((((path.app _).app _).app _).app _).app _).app _).app _⟩

inductive Mass (l r : T) (test : T → Int) : T → Int → Prop where
  | f {i a b x z w} : a ≈β l → b ≈β r → Mass l r test z w →
      Mass l r test (F i a b x z) (test x + w)
  | g {i a b} : a ≈β l → b ≈β r →
      Mass l r test (G i a b) (Quotient.fee test (sample l) i)
  | pair {x y u w} : Mass l r test x u → Mass l r test y w →
      Mass l r test (Commands.pair x y) (u + w)

variable {l r a b : T} {test : T → Int}

theorem Mass.unique {p u v} (m : Mass l r test p u) (n : Mass l r test p v) : u = v := by
  induction m generalizing v with
  | @f i a b x z w _ _ _ ih =>
    generalize e : F i a b x z = t at n
    cases n with
    | f _ _ q =>
      simp only [F,ask,cmd,ap.injEq] at e
      obtain ⟨⟨⟨_,rfl⟩,rfl⟩,_⟩ := e
      rw [ih q]
    | g | pair => cases e
  | @g i a b =>
    generalize e : G i a b = t at n
    cases n with
    | g =>
      simp only [G,ask,cmd,ap.injEq] at e
      rw [numInj e.1.1.1.1.1.2]
    | f | pair => cases e
  | pair _ _ h k =>
    cases n with
    | pair p q => rw [h p,k q]

theorem Mass.advance (stable : ∀ {u v}, u ≈β v → test u = test v)
    (i x) (p : a ≈β l) (q : b ≈β r) {z w} (m : Mass l r test z w) :
    Mass l r test (nextF i a b x z) (test x + w) := by
  have e : test x + w =
      test (sample a i) + ((test x + Quotient.fee test (sample l) (i+1)) + w) := by
    rw [Quotient.fee,show test (sample a i) = test (sample l i) from stable (p.app (.refl _))]
    omega
  rw [e]
  exact .f p q (.pair (.f p q (.g p q)) m)

theorem refill (agree : ∀ i, test (sample l i) = test (sample r i))
    (stable : ∀ {u v}, u ≈β v → test u = test v)
    (i) (p : a ≈β l) (q : b ≈β r) :
    Mass l r test (nextG i a b) (Quotient.fee test (sample l) i) := by
  have e : Quotient.fee test (sample l) i =
      (test (sample b i) + Quotient.fee test (sample l) (i+1)) + Quotient.fee test (sample l) i := by
    rw [Quotient.fee,agree i,show test (sample b i) = test (sample r i) from stable (q.app (.refl _))]
    omega
  rw [e]
  exact .pair (.f p q (.g p q)) (.g p q)

theorem Mass.finish (agree : ∀ i, test (sample l i) = test (sample r i))
    (stable : ∀ {u v}, u ≈β v → test u = test v)
    {p v w q} (m : Mass l r test p v) (step : Step w p q) :
    ∃ t, Path 0 q t ∧ (w = false → q = t) ∧ Mass l r test t v := by
  induction m generalizing q with
  | @f i _ _ x z v hl hr _ ih =>
    obtain ⟨a,b,y,_,ha,hb,hy,k,s⟩ := split (by decide) step
    obtain ⟨_,p,e,j⟩ := ih k
    have u := ha.par.conv.symm.trans hl
    have t := hb.par.conv.symm.trans hr
    rw [stable hy.par.conv]
    rcases s with rfl|⟨rfl,path⟩
    · exact ⟨_,(p.arg _).app _,fun n => congrArg (F i a b y) (e n),.f u t j⟩
    · exact ⟨_,joinFree path (joinFree ((p.arg _).app _) (advanceF ..)),by simp,
        j.advance stable i y u t⟩
  | @g i _ _ hl hr =>
    obtain ⟨a,b,_,_,ha,hb,hy,hz,s⟩ := split (by decide) step
    have u := ha.par.conv.symm.trans hl
    have t := hb.par.conv.symm.trans hr
    cases still (p:=ident) trivial hy.par
    cases still (p:=ident) trivial hz.par
    rcases s with rfl|⟨rfl,path⟩
    · exact ⟨_,.nil,fun _ => rfl,.g u t⟩
    · exact ⟨_,joinFree path (advanceG ..),by simp,refill agree stable i u t⟩
  | pair _ _ h k =>
    cases step with
    | app i j =>
      cases i with
      | app hd y =>
        rw [tagStill hd.par]
        obtain ⟨_,p,e,m⟩ := h y
        obtain ⟨_,q,f,g⟩ := k j
        exact ⟨_,applyFree (p.arg _) q,fun t => congr (congrArg Commands.pair (e t)) (f t),.pair m g⟩

end FrontierResearch.Hierarchy.Enumerable
