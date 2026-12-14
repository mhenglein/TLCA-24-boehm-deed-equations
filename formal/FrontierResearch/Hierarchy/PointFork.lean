import FrontierResearch.Hierarchy.PointCriterion

/-! A second field chooses which fresh head reads a call. A field
that can itself be read cannot be the bare second marker. -/
namespace FrontierResearch.Hierarchy.Fork
open T Trace Plotkin Layer Interpolate Contexts
local infixl:72 " ⬝ " => T.ap

def Ordinary (n i : Nat) := i ≠ n ∧ i ≠ n+1

inductive Read : Nat → T → T → Prop where
  | name {n i} : Ordinary n i → Read n (v i) (v i)
  | abs {n p q} : Read (n+1) p q → Read n (lam p) (lam q)
  | app {n p q r s} : Read n p q → Read n r s → Read n (p ⬝ r) (q ⬝ s)
  | first {n p q r s} : Read n p q → Read n r s →
      Read n (v n ⬝ p ⬝ r) (v n ⬝ q)
  | second {n p q} : Read n p q →
      Read n (v n ⬝ p ⬝ v (n+1)) (v (n+1) ⬝ q)

  | labelled {n p q r s} : Read n p q → Read n r s →
      Read n (v n ⬝ p ⬝ (v (n+1) ⬝ r)) (v (n+1) ⬝ s)

variable {n m i : Nat} {p q r s t : T} {σ τ : Env}

theorem Read.partialHead (h : Read n (v n ⬝ p) q) : False := by
  cases h with
  | app a _ => cases a with | name k => exact k.1 rfl

theorem Read.bare (h : Read n (v (n+1)) q) : False := by
  cases h with | name k => exact k.2 rfl

theorem Read.signal (h : Read n (v (n+1) ⬝ p) q) : False := by
  cases h with
  | app a _ => exact a.bare

theorem Read.unique (a : Read n p q) (b : Read n p r) : q = r := by
  induction a generalizing r with
  | name => cases b; rfl
  | abs _ ih => cases b with | abs g => rw [ih g]
  | app f _ l r =>
    cases b with
    | app u w => rw [l u,r w]
    | first | second | labelled => exact f.partialHead.elim
  | first _ g ih _ =>
    cases b with
    | app f _ => exact f.partialHead.elim
    | first y _ => rw [ih y]
    | second => exact g.bare.elim
    | labelled => exact g.signal.elim
  | second _ ih =>
    cases b with
    | app f _ => exact f.partialHead.elim
    | first _ g => exact g.bare.elim
    | second y => rw [ih y]
  | labelled _ _ _ ih =>
    cases b with
    | app f _ => exact f.partialHead.elim
    | first _ g => exact g.signal.elim
    | labelled _ y => rw [ih y]

theorem Read.rename (a : Read n p q) {f : Nat → Nat} (j : f n = m)
    (k : f (n+1) = m+1) (o : ∀ i, Ordinary n i → Ordinary m (f i)) :
    Read m (ren f p) (ren f q) := by
  induction a generalizing m f with
  | name g => exact .name (o _ g)
  | abs _ ih =>
    apply Read.abs
    apply ih (f:=up f) (by simp [up,j]) (by simp [up,k])
    intro i h
    cases i with
    | zero => simp [Ordinary,up]
    | succ i => simpa [Ordinary,up] using o i (by simpa [Ordinary] using h)
  | app _ _ l r => exact .app (l j k o) (r j k o)
  | first _ _ l r =>
    simp only [ren,j]
    exact .first (l j k o) (r j k o)
  | second _ l =>
    simp only [ren,j,k]
    exact .second (l j k o)
  | labelled _ _ l r =>
    simp only [ren,j,k]
    exact .labelled (l j k o) (r j k o)

theorem Read.rise (a : Read n p q) : Read (n+1) (wk p) (wk q) :=
  a.rename rfl rfl (fun _ h => by simpa [Ordinary] using h)

theorem Read.subst (a : Read n p q) (j : σ n = v m) (k : σ (n+1) = v (m+1))
    (u : τ n = v m) (w : τ (n+1) = v (m+1))
    (o : ∀ i, Ordinary n i → Read m (σ i) (τ i)) : Read m (sub σ p) (sub τ q) := by
  induction a generalizing m σ τ with
  | name g => exact o _ g
  | abs _ ih =>
    apply Read.abs
    apply ih (σ:=ext σ) (τ:=ext τ) (by simp [ext,j]) (by simp [ext,k])
      (by simp [ext,u]) (by simp [ext,w])
    intro i h
    cases i with
    | zero => exact .name (by simp [Ordinary])
    | succ i => exact (o i (by simpa [Ordinary] using h)).rise
  | app _ _ l r => exact .app (l j k u w o) (r j k u w o)
  | first _ _ l r =>
    simp only [sub,j,u]
    exact .first (l j k u w o) (r j k u w o)
  | second _ l =>
    simp only [sub,j,k,w]
    exact .second (l j k u w o)
  | labelled _ _ l r =>
    simp only [sub,j,k,w]
    exact .labelled (l j k u w o) (r j k u w o)

theorem Read.beta (a : Read (n+1) p q) (b : Read n r s) :
    Read n (sub (one r) p) (sub (one s) q) := by
  apply a.subst (σ:=one r) (τ:=one s) (m:=n) rfl rfl rfl rfl
  intro i h
  cases i with
  | zero => exact b
  | succ i => exact .name (by simpa [Ordinary] using h)

theorem Read.step (a : Read n p q) (b : Par p r) : ∃ s, Read n r s ∧ Par q s := by
  induction a generalizing r with
  | name h => cases b; exact ⟨_,.name h,.var _⟩
  | abs _ ih =>
    cases b with
    | abs g =>
      obtain ⟨_,c,d⟩ := ih g
      exact ⟨_,.abs c,.abs d⟩
  | app f _ l r =>
    cases b with
    | app g h =>
      obtain ⟨_,c,d⟩ := l g
      obtain ⟨_,u,w⟩ := r h
      exact ⟨_,.app c u,.app d w⟩
    | beta g h =>
      obtain ⟨_,c,d⟩ := l (.abs g)
      obtain ⟨_,u,w⟩ := r h
      cases f
      cases c with
      | abs c => cases d with | abs d => exact ⟨_,c.beta u,.beta d w⟩
  | first _ _ l r =>
    cases b with
    | app g h =>
      cases g with
      | app x y =>
        cases x
        obtain ⟨_,c,d⟩ := l y
        obtain ⟨_,u,_⟩ := r h
        exact ⟨_,.first c u,.app (.var _) d⟩
  | second _ l =>
    cases b with
    | app g h =>
      cases h
      cases g with
      | app x y =>
        cases x
        obtain ⟨_,c,d⟩ := l y
        exact ⟨_,.second c,.app (.var _) d⟩
  | labelled _ _ l r =>
    cases b with
    | app g h =>
      cases g with
      | app x y =>
        cases x
        cases h with
        | app u v =>
          cases u
          obtain ⟨_,a,_⟩ := l y
          obtain ⟨_,c,d⟩ := r v
          exact ⟨_,.labelled a c,.app (.var _) d⟩

theorem Read.run (a : Read n p q) (b : Run i p r) : ∃ s, Read n r s ∧ Run i q s := by
  induction b generalizing q with
  | nil => exact ⟨_,a,.nil⟩
  | step b _ ih =>
    obtain ⟨_,c,d⟩ := a.step b
    obtain ⟨_,u,w⟩ := ih c
    exact ⟨_,u,.step d w⟩

theorem Read.reflect (a : Read n p q) (b : Read n r s) (e : p ≈β r) : q ≈β s := by
  obtain ⟨_,_,_,l,h⟩ := e
  obtain ⟨_,c,d⟩ := a.run l
  obtain ⟨_,u,w⟩ := b.run h
  cases c.unique u
  exact d.conv.trans w.conv.symm

theorem Read.plain (a : Scope n p) : Read n p p := by
  induction p generalizing n with
  | v i => exact .name (by simp at a; unfold Ordinary; omega)
  | lam _ ih => exact .abs (ih a)
  | ap _ _ l r => exact .app (l a.1) (r a.2)

/-- The four slots are the calling head, its second marker, a
delay used as data, and the candidate. Locals precede them. -/
def Safe (n : Nat) := Passive (n+4) (n+2)
def Open (n : Nat) (p : T) := Safe n p ∧ Head p ∧ Head (sub (put (n+2) ident) p)

theorem Safe.plain (h : Closed p) (g : Normal p) : Safe n p :=
  ⟨Diagram.widen h (Nat.zero_le _),g,by rw [fixed h]; exact g⟩

theorem Safe.var (h : i < n+4) : Safe n (v i) := by
  refine ⟨h,trivial,?_⟩
  simp only [sub,put]
  split <;> trivial

theorem Open.var (h : i < n+4) (g : i ≠ n+2) : Open n (v i) :=
  ⟨Safe.var h,by simp [Head],by simp [Head,put,g]⟩

theorem Open.app (a : Open n p) (b : Safe n q) : Open n (p ⬝ q) :=
  ⟨⟨⟨a.1.1,b.1⟩,⟨a.2.1,a.1.2.1,b.2.1⟩,a.2.2,a.1.2.2,b.2.2⟩,
    by simp [Head],by simp [Head]⟩

theorem safeAbs : Passive (n+1) (i+1) p ↔ Passive n i (lam p) := by
  simp only [Passive,Scope,Normal,sub,putExt,show wk ident = ident from rfl]

theorem Safe.abs (a : Safe (n+1) p) : Safe n (lam p) := safeAbs.mp a

def fillMark (n : Nat) := put (n+1) (v (n+2) ⬝ ident)

theorem fillExt (n) : ext (fillMark n) = fillMark (n+1) := by
  rw [fillMark,putExt]; rfl

theorem fillVar {i} (h : i ≠ n+1) : sub (fillMark n) (v i) = v i := by
  simp [fillMark,put,h]

structure Render (n : Nat) (t : T) (p q : T) : Prop where
  safe : Safe n p
  read : Read n p q
  agree : sub (fillMark n) p ≈β t

theorem Render.abs (a : Render (n+1) t p q) : Render n (lam t) (lam p) (lam q) :=
  ⟨a.safe.abs,.abs a.read,by rw [sub,fillExt]; exact a.agree.abs⟩

theorem Render.app {u} (a : Render n t p q) (f : Open n p) (b : Render n u r s) :
    Render n (t ⬝ u) (p ⬝ r) (q ⬝ s) :=
  ⟨(f.app b.safe).1,.app a.read b.read,a.agree.app b.agree⟩

theorem Render.var (h : i < n+4) (g : Ordinary n i) : Render n (v i) (v i) (v i) :=
  ⟨.var h,.name g,by rw [fillVar g.2]; exact .refl _⟩

def after (x) := fun i => if i < 4 then ext (tripleEnv x (eta (v 1)) (v 0)) i else v i
def before (x) := ext (tripleEnv x (eta (v 0)) (v 0 ⬝ ident))

theorem independent (x) (cx : Closed x) (a : Read 0 p q) :
    Read 0 (sub (after x) p) (sub (after x) q) := by
  apply a.subst (σ:=after x) (τ:=after x) (m:=0) rfl rfl rfl rfl
  intro i h
  match i with
  | 0 => exact (h.1 rfl).elim
  | 1 => exact (h.2 rfl).elim
  | 2 => exact .abs (.app (.name (by unfold Ordinary; decide)) (.name (by unfold Ordinary; decide)))
  | 3 =>
    change Read 0 (wk x) (wk x)
    rw [wk,fixedRen cx]; exact .plain cx
  | i+4 =>
    simp only [after,if_neg (show ¬ i+4 < 4 by omega)]
    exact .name (by unfold Ordinary; omega)

theorem transfer (x) (cx : Closed x) (h : Simple x) {u} (a : Render 0 t p q)
    (b : Render 0 u r s) (g : sub (before x) t ≈β sub (before x) u) :
    sub (after x) q ≈β sub (after x) s := by
  have fill {p} (s : Scope 4 p) :
      sub (before x) (sub (fillMark 0) p) ≈β sub (before x) p := by
    rw [subSub]
    apply subCongr s
    apply four
    · exact .refl _
    · exact (Par.beta (idle (v 2 ⬝ v 0)) (idle ident)).conv
    · exact .refl _
    · exact .refl _
  have left := (fill a.safe.1).symm.trans (a.agree.inst (before x))
  have right := (fill b.safe.1).symm.trans (b.agree.inst (before x))
  have e := h (lam p) (lam r) (safeAbs.mp a.safe) (safeAbs.mp b.safe)
    (left.trans (g.trans right.symm)).abs
  have z := e.inst (push (v 1) (one (v 0)))
  rw [evalSub (safeAbs.mp a.safe).1,evalSub (safeAbs.mp b.safe).1,subEta,fixed cx] at z
  apply (independent x cx a.read).reflect (independent x cx b.read)
  have changed {t} (g : Scope 4 t) :
      sub (after x) t = sub (ext (tripleEnv x (eta (v 1)) (v 0))) t :=
    agree g (fun _ i => if_pos i)
  rw [changed a.safe.1,changed b.safe.1]
  exact (wrap_iff 1 _ _).mp z

end FrontierResearch.Hierarchy.Fork
