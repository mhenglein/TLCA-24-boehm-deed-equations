import FrontierResearch.Hierarchy.PointModel
import FrontierResearch.Hierarchy.PointSlot

/-! On normal syntax, a closed row can preserve any specified list of
true one-argument node equations while reflecting every equality. -/
namespace FrontierResearch.Hierarchy.Ground
open T Commands Rows Trace Candidate Plotkin
open Hierarchy.Quotient (Form Good Active bare value readerClosed)
local infixl:72 " ⬝ " => T.ap

variable {x t p q u w : T} {n : Nat} {s : Alphabet}

def Lambda (x) := Closed x ∧ eta x ≈β x

theorem readMeaning (s : Alphabet) (p) : meaning (Quotient.reader s) p ≈β value s p := by
  induction p with
  | atom => exact .refl _
  | abs _ ih => exact ih.abs
  | app _ _ l r => exact l.app r
  | box _ ih => exact ((Conv.refl _).app ih).trans (Quotient.read ..)

theorem lambdaReader (s) : Lambda (Quotient.reader s) := ⟨readerClosed _,etaLam _⟩

theorem parseAny {m} {a : T → Env} (j : Normal t) (w : Scope m t)
    (h : ∀ i, i < m → (∃ l, ∀ x, Lambda x → a x i = v l) ∨ ∀ x, Lambda x → a x i = x) :
    ∃ p, Good p ∧ (∀ x, Lambda x → sub (a x) t ≈β meaning x p) ∧
      (Head t → Active p ∨ p = bare) := by
  induction t generalizing a m with
  | v i =>
    rcases h i w with ⟨l,e⟩|e
    · exact ⟨.atom l,.atom _,fun x cx => literal (e x cx),fun _ => .inl trivial⟩
    · refine ⟨bare,.abs (.box (.atom _)),?_,fun _ => .inr rfl⟩
      intro x cx
      rw [sub,e x cx]
      have y := cx.2.symm
      unfold eta wk at y
      rw [fixedRen cx.1] at y
      exact y
  | lam _ ih =>
    have lift (i) (g : i < m+1) :
        (∃ l, ∀ x, Lambda x → ext (a x) i = v l) ∨ ∀ x, Lambda x → ext (a x) i = x := by
      cases i with
      | zero => exact .inl ⟨0,fun _ _ => rfl⟩
      | succ i =>
        rcases h i (by omega) with ⟨l,e⟩|e
        · exact .inl ⟨l+1,fun x cx => by rw [ext,e x cx]; rfl⟩
        · exact .inr fun x cx => by rw [ext,e x cx,fixedRen cx.1]
    obtain ⟨p,g,e,_⟩ := ih (a:=fun x => ext (a x)) j w lift
    exact ⟨.abs p,.abs g,fun x cx => (e x cx).abs,fun hp => (hp _ rfl).elim⟩
  | ap _ _ l r =>
    obtain ⟨p,g,e,b⟩ := l j.2.1 w.1 h
    obtain ⟨q,f,d,_⟩ := r j.2.2 w.2 h
    rcases b j.1 with act|rfl
    · exact ⟨.app p q,.app act g f,fun x cx => (e x cx).app (d x cx),fun _ => .inl trivial⟩
    · refine ⟨.box q,.box f,?_,fun _ => .inl trivial⟩
      intro x cx
      have y := cx.2
      unfold eta wk at y
      rw [fixedRen cx.1] at y
      exact ((e x cx).trans y).app (d x cx)

theorem parseRow (ct : Scope (n+1) t) (nt : Normal t) :
    ∃ p, Good p ∧ (∀ x, Lambda x → sub (row n x) t ≈β meaning x p) ∧
      ∀ s, sub (row n (Quotient.reader s)) t ≈β value s p := by
  have e (i) (hi : i < n+1) :
      (∃ j, ∀ x, Lambda x → row n x i = v j) ∨ ∀ x, Lambda x → row n x i = x := by
    by_cases b : i < n
    · exact .inl ⟨i,fun x _ => tail b x⟩
    · have : i = n := by omega
      subst i
      exact .inr fun _ cx => first cx.1 _
  obtain ⟨p,g,u,_⟩ := parseAny (a:=row n) nt ct e
  exact ⟨p,g,u,fun s => (u _ (lambdaReader s)).trans (readMeaning ..)⟩

def rowAt (n s) := taggedRow n (Quotient.reader s) (readerClosed _) 1

theorem atRow {p : Form} (h : sub (row n (Quotient.reader s)) t ≈β value s p) :
    sub (rowAt n s).val t ≈β taggedValue s p := by
  simpa only [rowAt,taggedRow,subSub,taggedValue] using h.inst (labels 1)

def SoundAt (x : T) {m : Nat} (r : Assignment (m+1)) := ∀ p q,
    Input (m+1) p → Input (m+1) q →
    sub r.val p ≈β sub r.val q → sub (row m x) p ≈β sub (row m x) q

theorem sound (cx : Lambda x) (h : Reflects x s) (n) : SoundAt x (rowAt n s) := by
  intro p q a b e
  obtain ⟨_,j,l,k⟩ := parseRow a.1 a.2.2
  obtain ⟨_,m,y,z⟩ := parseRow b.1 b.2.2
  exact (changeSides (l x cx) (y x cx)).mpr
    (h _ _ j m ((changeSides (atRow (k s)) (atRow (z s))).mp e))

theorem keepOne (cx : Lambda x)
    (a : Input (n+1) (v n ⬝ p)) (b : Input (n+1) (v n ⬝ q))
    (eq : sub (row n x) (v n ⬝ p) ≈β sub (row n x) (v n ⬝ q)) :
    ∃ s, SoundAt x (rowAt n s) ∧
      sub (rowAt n s).val (v n ⬝ p) ≈β sub (rowAt n s).val (v n ⬝ q) := by
  obtain ⟨p',j,l,k⟩ := parseRow a.1.2 a.2.2.2.2
  obtain ⟨q',m,y,z⟩ := parseRow b.1.2 b.2.2.2.2
  simp only [sub,first cx.1] at eq
  have f := (changeSides ((Conv.refl x).app (l x cx)) ((Conv.refl x).app (y x cx))).mp eq
  let e : Entry x := ⟨p',q',⟨j,m⟩,f⟩
  obtain ⟨s,h,g⟩ := finite cx.1 [e]
  refine ⟨s,sound cx h n,?_⟩
  have r : (rowAt n s).val n = Quotient.reader s := by
    change sub (labels 1) (row n (Quotient.reader s) n) = _
    rw [first (readerClosed _),fixed (readerClosed _)]
  simp only [sub,r]
  exact (changeSides (((Conv.refl _).app (atRow (k s))).trans (Quotient.read ..))
    (((Conv.refl _).app (atRow (z s))).trans (Quotient.read ..))).mpr (g e (by simp))

/-- A true side headed by the first name with exactly one argument
can never lose against an arbitrary second equation on all probes. -/
theorem transfer {c} (hc : Markers (n+1) c) (cx : Closed x)
    (a : Input (n+1) (v n ⬝ p)) (b : Input (n+1) (v n ⬝ q))
    (j : Input (n+1) u) (k : Input (n+1) w)
    (incl : EncodedInclusion c (v n ⬝ p) (v n ⬝ q) u w)
    (eq : Solves (wrap (n+1) (v n ⬝ p)) (wrap (n+1) (v n ⬝ q)) x) :
    Solves (wrap (n+1) u) (wrap (n+1) w) x := by
  by_cases l : ∃ y, x ≈β lam y
  · obtain ⟨y,d⟩ := l
    have g : Lambda x := ⟨cx,(etaCongr d).trans ((etaLam y).trans d.symm)⟩
    obtain ⟨s,h,e⟩ := keepOne g a b (Probe.originalRow.mp eq)
    exact Probe.originalRow.mpr (h _ _ j k ((relation hc a b j k).mp incl _
      (rowAt n s).property e))
  · have sh : Shell x := ⟨0,x,cx,.inl (fun y d => l ⟨y,d⟩),rfl⟩
    apply (twoRows sh j k).mpr
    intro i h
    exact (relation hc a b j k).mp incl _ (taggedRow n x cx i).property ((twoRows sh a b).mp eq i h)

end FrontierResearch.Hierarchy.Ground
