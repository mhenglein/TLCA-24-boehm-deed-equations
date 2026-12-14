import FrontierResearch.Hierarchy.PointSplit

/-! A three-argument marker. One of the two tests is compared
with a recomputation on the first argument. A fixed exception
can include the marker itself. All externals are shifted under
the local binders. -/
namespace FrontierResearch.Hierarchy.Nested
open T Rows Plotkin Trace Layer
local infixl:72 " ⬝ " => T.ap

def field (b : Bool) (l r : T) := if b then r else l

structure Test where
  last : Bool
  atArg : T
  arg : T
  exception : T
  apart : ¬ exception ≈β arg ⬝ atArg

/-- The free name at n is the marker. It can be read as the
function name n or, on a prescribed exception, as a value n+2. -/
inductive Read (d : Test) : Nat → T → T → Prop where
  | name {n i} : i < n → Read d n (v i) (v i)
  | param {n i} : Read d n (v (i+1+n)) (v (i+1+n))
  | abs {n p q} : Read d (n+1) p q → Read d n (lam p) (lam q)
  | app {n p q r t} : Read d n p q → Read d n r t → Read d n (p ⬝ r) (q ⬝ t)
  | regular {n r t l s} : Read d n r t →
      field d.last l s ≈β r ⬝ over n d.atArg →
      Read d n (v n ⬝ r ⬝ l ⬝ s) (v n ⬝ t)
  | exceptional {n r l s} : r ≈β over n d.arg →
      field d.last l s ≈β over n d.exception →
      Read d n (v n ⬝ r ⬝ l ⬝ s) (v (n+2))

variable {d : Test} {n m i : Nat} {p q r s t u l : T}

theorem Read.ofName (h : Read d n (v i) q) : v i = q := by cases h <;> rfl

theorem Read.noMark (h : Read d n (v n) q) : False := by
  generalize g : v n = p at h
  cases h <;> simp_all <;> omega

theorem Read.noOne (h : Read d n (v n ⬝ r) q) : False := by
  cases h with | app a _ => exact a.noMark

theorem Read.noTwo (h : Read d n (v n ⬝ r ⬝ t) q) : False := by
  cases h with | app a _ => exact a.noOne

theorem mismatch (f : s ≈β r ⬝ over n d.atArg)
    (i : r ≈β over n d.arg) (j : s ≈β over n d.exception) : False := by
  apply d.apart
  apply overReflect (n:=n)
  exact j.symm.trans (f.trans (i.app (.refl _)))

theorem Read.unique (g : Read d n p q) (h : Read d n p t) : q = t := by
  induction g generalizing t with
  | name e => cases h <;> rfl
  | param => exact h.ofName
  | abs _ ih => cases h with | abs h => rw [ih h]
  | app f _ x y =>
    cases h with
    | app u w => rw [x u,y w]
    | regular => exact f.noTwo.elim
    | exceptional => exact f.noTwo.elim
  | regular _ e ih =>
    cases h with
    | app f _ => exact f.noTwo.elim
    | regular h _ => rw [ih h]
    | exceptional i j => exact (mismatch e i j).elim
  | exceptional i j =>
    cases h with
    | app f _ => exact f.noTwo.elim
    | regular _ e => exact (mismatch e i j).elim
    | exceptional => rfl

theorem fieldMap (b : Bool) (f : T → T) (l r) :
    f (field b l r) = field b (f l) (f r) := by cases b <;> rfl

theorem fieldConv (b : Bool) (e : p ≈β q) (j : r ≈β s) :
    field b p r ≈β field b q s := by cases b; exact e; exact j

theorem Read.rename (h : Read d n p q) {f : Nat → Nat}
    (mark : Higher n m f) (a : ∀ i, i < n → f i < m) : Read d m (ren f p) (ren f q) := by
  induction h generalizing m f with
  | name i => exact .name (a _ i)
  | @param n i =>
    simp only [ren,mark (i+1)]
    exact .param
  | abs _ ih =>
    apply Read.abs
    apply ih (f:=up f) mark.more
    intro i j
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (a i (Nat.lt_of_succ_lt_succ j))
  | app _ _ l r => exact .app (l mark a) (r mark a)
  | regular _ e ih =>
    simp only [ren,mark.atMark]
    apply Read.regular (ih mark a)
    simpa only [ren,renOver mark,fieldMap] using e.map (ren f) (fun g => g.rename _)
  | @exceptional n _ _ _ i e =>
    have j : f (n+2) = m+2 := by simpa [Nat.add_comm] using mark 2
    simp only [ren,mark.atMark,j]
    apply Read.exceptional
    · simpa only [renOver mark] using i.map (ren f) (fun g => g.rename _)
    · simpa only [renOver mark,fieldMap] using e.map (ren f) (fun g => g.rename _)

theorem Read.rise (g : Read d n p q) : Read d (n+1) (wk p) (wk q) :=
  g.rename (higherSucc _) (fun _ h => Nat.succ_lt_succ h)

theorem Read.subst (h : Read d n p q) {σ τ : Env} (mark : Above n m σ)
    (other : Above n m τ) (a : ∀ i, i < n → Read d m (σ i) (τ i)) :
    Read d m (sub σ p) (sub τ q) := by
  induction h generalizing m σ τ with
  | name i => exact a _ i
  | @param n i =>
    simp only [sub,mark (i+1),other (i+1)]
    exact .param
  | abs _ ih =>
    apply Read.abs
    apply ih (σ:=ext σ) (τ:=ext τ) mark.more other.more
    intro i hi
    cases i with
    | zero => exact .name (Nat.zero_lt_succ _)
    | succ i => exact (a i (by omega)).rise
  | app _ _ l r => exact .app (l mark other a) (r mark other a)
  | regular _ e ih =>
    simp only [sub,mark.atMark,other.atMark]
    apply Read.regular (ih mark other a)
    simpa only [sub,subOver mark,fieldMap] using e.inst σ
  | @exceptional n _ _ _ i e =>
    have j : τ (n+2) = v (m+2) := by simpa [Nat.add_comm] using other 2
    simp only [sub,mark.atMark,j]
    apply Read.exceptional
    · simpa only [subOver mark] using i.inst σ
    · simpa only [subOver mark,fieldMap] using e.inst σ

theorem Read.beta (b : Read d (n+1) p q) (j : Read d n r s) :
    Read d n (sub (one r) p) (sub (one s) q) := by
  apply b.subst (σ:=one r) (τ:=one s) (m:=n) (aboveOne _ _) (aboveOne _ _)
  intro i l
  cases i with
  | zero => exact j
  | succ i => exact .name (Nat.lt_of_succ_lt_succ l)

theorem Read.step (h : Read d n p q) (j : Par p r) : ∃ s, Read d n r s ∧ Par q s := by
  induction h generalizing r with
  | name a => cases j; exact ⟨_,.name a,.var _⟩
  | param => cases j; exact ⟨_,.param,.var _⟩
  | abs _ ih =>
    cases j with
    | abs j =>
      obtain ⟨_,g,k⟩ := ih j
      exact ⟨_,.abs g,.abs k⟩
  | app hx _ l r =>
    cases j with
    | app x y =>
      obtain ⟨_,f,g⟩ := l x
      obtain ⟨_,h,k⟩ := r y
      exact ⟨_,.app f h,.app g k⟩
    | beta x y =>
      obtain ⟨_,f,g⟩ := l (.abs x)
      obtain ⟨_,h,k⟩ := r y
      cases hx
      cases f with
      | abs f =>
        cases g with
        | abs g => exact ⟨_,f.beta h,.beta g k⟩
  | regular _ e ih =>
    cases j with
    | app x y =>
      cases x with
      | app z l =>
        cases z with
        | app a b =>
          cases a
          obtain ⟨_,h,k⟩ := ih b
          have w := (fieldConv d.last l.conv y.conv).symm.trans (e.trans (b.conv.app (.refl _)))
          exact ⟨_,.regular h w,.app (idle _) k⟩
  | exceptional i e =>
    cases j with
    | app x y =>
      cases x with
      | app z l =>
        cases z with
        | app a b =>
          cases a
          exact ⟨_,.exceptional (b.conv.symm.trans i)
            ((fieldConv d.last l.conv y.conv).symm.trans e),idle _⟩

theorem Read.run (h : Read d n p q) (j : Run i p r) : ∃ s, Read d n r s ∧ Run i q s := by
  induction j generalizing q with
  | nil => exact ⟨_,h,.nil⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.step a
    obtain ⟨_,w,z⟩ := ih u
    exact ⟨_,w,.step v z⟩

theorem Read.reflect (h : Read d n p q) (k : Read d n r s) (e : p ≈β r) : q ≈β s := by
  obtain ⟨_,_,_,l,g⟩ := e
  obtain ⟨_,a,b⟩ := h.run l
  obtain ⟨_,u,v⟩ := k.run g
  cases a.unique u
  exact b.conv.trans v.conv.symm

theorem Read.plain (h : Scope n p) : Read d n p p := by
  induction p generalizing n with
  | v => exact .name h
  | lam _ ih => exact .abs (ih h)
  | ap _ _ l r => exact .app (l h.1) (r h.2)

theorem Read.inside {k σ τ} (h : Scope k p) (g : ∀ i, i < k → Read d n (σ i) (τ i)) :
    Read d n (sub σ p) (sub τ p) := by
  induction p generalizing k n σ τ with
  | v => exact g _ h
  | ap _ _ l r => exact .app (l h.1 g) (r h.2 g)
  | lam _ ih =>
    apply Read.abs
    apply ih h
    intro i hi
    cases i with
    | zero => exact .name (Nat.zero_lt_succ _)
    | succ i => exact (g i (by omega)).rise

end FrontierResearch.Hierarchy.Nested
