import FrontierResearch.Hierarchy.PointKernel
import FrontierResearch.Residuals
import FrontierResearch.Reuse.Reflection

/-! Normal inputs at the quotient readers. A node is a consumed first
argument. The reader on its own is an abstraction with one node in it. -/
namespace FrontierResearch.Hierarchy.Quotient
open T Commands Program Rows Candidate
local infixl:72 " ⬝ " => T.ap

inductive Form
  | atom (i : Nat)
  | box (p : Form)
  | app (p q : Form)
  | abs (p : Form)

def bare := Form.abs (.box (.atom 0))

def value (s : Alphabet) : Form → T
  | .atom i => v i
  | .box p => node s (value s p)
  | .app p q => value s p ⬝ value s q
  | .abs p => lam (value s p)

def Fits (k : Nat) : Form → Prop
  | .atom i => i < k
  | .box p => Fits k p
  | .app p q => Fits k p ∧ Fits k q
  | .abs p => Fits (k+1) p

def Active : Form → Prop
  | .abs _ => False
  | _ => True

inductive Good : Form → Prop
  | atom (i) : Good (.atom i)
  | box {p} : Good p → Good (.box p)
  | app {p q} : Active p → Good p → Good q → Good (.app p q)
  | abs {p} : Good p → Good (.abs p)

variable {s : Alphabet} {k : Nat} {σ : Env} {p q : Form}

theorem fitsScope (s) (h : Fits k p) : Scope k (value s p) := by
  induction p generalizing k with
  | atom => exact h
  | abs _ l => exact l h
  | app _ _ l r => exact ⟨l h.1,r h.2⟩
  | box p l =>
    have j : Scope 1 (node s (v 0)) := readerClosed s
    have a := scopeSub (s:=one (value s p)) (m:=k) j (by
      intro i hi
      have : i = 0 := by omega
      subst i
      exact l h)
    rw [subNode] at a
    exact a

/-- Parse once for every alphabet. Keeping the original names here
allows a separate substitution of rigid tags after parsing. -/
theorem parse {m t} {a : Alphabet → Env} (j : Normal t) (w : Scope m t)
    (h : ∀ i, i < m → (∃ l, l < k ∧ ∀ s, a s i = v l) ∨ ∀ s, a s i = reader s) :
    ∃ p, Good p ∧ Fits k p ∧ (∀ s, sub (a s) t ≈β value s p) ∧
      (Head t → Active p ∨ p = bare) := by
  induction t generalizing a m k with
  | v i =>
    rcases h i w with ⟨l,u,e⟩|e
    · exact ⟨.atom l,.atom _,u,fun s => by rw [sub,e]; exact .refl _,fun _ => .inl trivial⟩
    · exact ⟨bare,.abs (.box (.atom _)),Nat.zero_lt_succ _,
        fun s => by rw [sub,e]; exact .refl _,fun _ => .inr rfl⟩
  | lam _ ih =>
    have lift (i) (g : i < m+1) :
        (∃ l, l < k+1 ∧ ∀ s, ext (a s) i = v l) ∨ ∀ s, ext (a s) i = reader s := by
      cases i with
      | zero => exact .inl ⟨0,by omega,fun _ => rfl⟩
      | succ i =>
        rcases h i (by omega) with ⟨l,u,e⟩|e
        · exact .inl ⟨l+1,by omega,fun s => by rw [ext,e]; rfl⟩
        · exact .inr (fun s => by rw [ext,e,fixedRen (readerClosed _)])
    obtain ⟨p,g,u,e,_⟩ := ih (a:=fun s => ext (a s)) j w lift
    exact ⟨.abs p,.abs g,u,fun s => (e s).abs,fun hp => (hp _ rfl).elim⟩
  | ap _ _ l r =>
    obtain ⟨p,g,u,e,b⟩ := l j.2.1 w.1 h
    obtain ⟨q,f,z,d,_⟩ := r j.2.2 w.2 h
    rcases b j.1 with act|rfl
    · exact ⟨.app p q,.app act g f,⟨u,z⟩,fun s => (e s).app (d s),fun _ => .inl trivial⟩
    · exact ⟨.box q,.box f,z,fun s => ((e s).app (d s)).trans (read s _),fun _ => .inl trivial⟩

theorem parseRow {n t} (h : Input (n+1) t) :
    ∃ p, Good p ∧ ∀ s, sub (row n (reader s)) t ≈β value s p := by
  have slot (i) (e : i < n+1) :
      (∃ l, l < n ∧ ∀ s, row n (reader s) i = v l) ∨ ∀ s, row n (reader s) i = reader s := by
    by_cases j : i < n
    · exact .inl ⟨_,j,fun _ => tail j _⟩
    · have : i = n := by omega
      subst i
      exact .inr fun s => first (readerClosed s) n
  obtain ⟨p,g,_,e,_⟩ := parse (a:=fun s => row n (reader s)) h.2.2 h.1 slot
  exact ⟨p,g,e⟩

theorem parseClass (σ) {x} (h : InClass Normal s x) :
    ∃ q, Good q ∧ Fits 0 q ∧ x ≈β sub σ (value s q) := by
  obtain ⟨t,j,e⟩ := h
  obtain ⟨m,w⟩ := Diagram.finiteScope t
  obtain ⟨q,g,b,f,_⟩ := parse (a:=fun s _ => reader s) (k:=0) j w (fun _ _ => .inr fun _ => rfl)
  exact ⟨q,g,b,by rw [fixed (fitsScope s b)]; exact e.trans (f s)⟩

/-- Reify a form using a distinguished free variable for the reader. -/
theorem reify (g : Good p) (h : Fits k p) (id : ∀ i, i < k → σ i = v i)
    (hit : σ k = reader s) :
    ∃ t, Normal t ∧ sub σ t ≈β value s p ∧ (Active p → Head t) := by
  induction g generalizing k σ with
  | atom i => exact ⟨v i,trivial,by rw [sub,id i h]; exact .refl _,by simp [Head]⟩
  | box _ ih =>
    obtain ⟨t,j,e,_⟩ := ih h id hit
    refine ⟨v k ⬝ t,⟨by simp [Head],trivial,j⟩,?_,by simp [Head]⟩
    rw [sub,sub,hit]
    exact ((Conv.refl _).app e).trans (read _ _)
  | app a _ _ l r =>
    obtain ⟨t,j,e,b⟩ := l h.1 id hit
    obtain ⟨u,w,f,_⟩ := r h.2 id hit
    exact ⟨t ⬝ u,⟨b a,j,w⟩,e.app f,by simp [Head]⟩
  | abs _ ih =>
    have i (l) (hl : l < k+1) : ext σ l = v l := by
      cases l with
      | zero => rfl
      | succ l => rw [ext,id l (by omega)]; rfl
    obtain ⟨t,j,e,_⟩ := ih h i (by rw [ext,hit,fixedRen (readerClosed _)])
    exact ⟨lam t,j,e.abs,fun a => False.elim a⟩

theorem normalMember (s σ) (g : Good p) (h : Fits 0 p) :
    InClass Normal s (sub σ (value s p)) := by
  rw [fixed (fitsScope s h)]
  obtain ⟨t,j,e,_⟩ := reify (σ:=fun _ => reader s) (s:=s) g h (by intros; omega) rfl
  exact ⟨t,j,e.symm⟩

theorem taggedId : Tagged 1 v := ⟨fun i => .inl ⟨i,rfl⟩,fun _ _ => v.inj⟩

theorem rigidTag (i) : Rigid (tag i) := rigidApp rigidLoop _

theorem rigid (s) (t : Tagged 1 σ) (g : Good p) (a : Active p) :
    Rigid (sub σ (value s p)) := by
  induction g with
  | atom i => exact hardVar i t
  | box =>
    rw [value,subNode]
    exact rigidApp (rigidTag 0) _
  | app b _ _ l _ => exact rigidApp (l b) _
  | abs => exact False.elim a

theorem notLoopApp {x y} (r : Rigid x) : ¬ x ⬝ y ≈β loop := by
  have same {n q} (g : Run n loop q) : q = loop := by
    induction n with
    | zero => cases g; rfl
    | succ _ ih =>
      cases g with
      | step e w => rw [loopStill e] at w; exact ih w
  rintro ⟨_,_,_,l,h⟩
  obtain ⟨_,_,eq,j,_⟩ := Rows.peel r l
  have e := (ap.inj (eq.symm.trans (same h))).1
  rw [e] at j
  exact r _ j

theorem notLoop (s) (t : Tagged 1 σ) (g : Good p) :
    ¬ sub σ (value s p) ≈β loop := by
  intro e
  cases g with
  | atom i =>
    rw [value,sub] at e
    rcases t.1 i with ⟨j,b⟩|⟨j,_,b⟩ <;> rw [b] at e
    · exact Reuse.closedVar (tagClosed 0).1 rigidLoop e.symm
    · exact notLoopApp rigidLoop e
  | abs => exact rigidLoop _ e.symm
  | app a f _ => exact notLoopApp (rigid s t f a) e
  | box =>
    rw [value,subNode] at e
    exact notLoopApp (rigidTag _) e

theorem notRoot (s) (t : Tagged 1 σ) (g : Good p) :
    ¬ sub σ (value s p) ≈β tag 0 := by
  intro e
  cases g with
  | atom i =>
    rw [value,sub] at e
    rcases t.1 i with ⟨j,b⟩|⟨j,h,b⟩ <;> rw [b] at e
    · exact Reuse.appVar rigidLoop e.symm
    · have lab : labels 0 j ≈β labels 0 0 := by simpa [labels] using e
      obtain ⟨_,_,_,l,r⟩ := lab
      have z := (labelsTagged 0).2
        ((frozenVar (labelsTagged 0) l).symm.trans (frozenVar (labelsTagged 0) r))
      omega
  | abs => exact rigidTag _ _ e.symm
  | app a f _ => exact notLoop s t f (cancel (rigid s t f a) rigidLoop e).1
  | box =>
    rw [value,subNode] at e
    exact notLoopApp rigidLoop (cancel (rigidTag _) rigidLoop e).1

theorem notAtom {x y i} (t : Tagged 1 σ) (r : Rigid x) (b : ¬ x ≈β loop) :
    ¬ x ⬝ y ≈β σ i := by
  intro e
  rcases t.1 i with ⟨j,h⟩|⟨j,_,h⟩ <;> rw [h] at e
  · exact Reuse.appVar r e
  · exact b (cancel r rigidLoop e).1

/-- Each constructor of a form remains recognizable on the tagged side.
Only a node can identify unequal arguments. -/
inductive Match (s : Alphabet) (σ : Env) : Form → Form → Prop
  | atom (i) : Match s σ (.atom i) (.atom i)
  | box {p q : Form} : H s 0 (sub σ (value s p)) ≈β H s 0 (sub σ (value s q)) →
      Match s σ (.box p) (.box q)
  | app {p q r u : Form} : sub σ (value s p) ≈β sub σ (value s r) →
      sub σ (value s q) ≈β sub σ (value s u) → Match s σ (.app p q) (.app r u)
  | abs {p q : Form} : sub (ext σ) (value s p) ≈β sub (ext σ) (value s q) →
      Match s σ (.abs p) (.abs q)

theorem decompose (t : Tagged 1 σ) (g : Good p) (f : Good q)
    (e : sub σ (value s p) ≈β sub σ (value s q)) : Match s σ p q := by
  cases g with
  | atom i =>
    cases f with
    | atom j =>
      obtain ⟨_,_,_,l,r⟩ := e
      rw [t.2 ((frozenVar t l).symm.trans (frozenVar t r))]
      exact .atom _
    | abs => exact (hardVar i t _ e).elim
    | box =>
      simp only [value,subNode,sub] at e
      exact (notAtom t (rigidTag _) (notLoopApp rigidLoop) e.symm).elim
    | app a f _ => exact (notAtom t (rigid s t f a) (notLoop s t f) e.symm).elim
  | box =>
    rw [value,subNode] at e
    cases f with
    | atom => exact (notAtom t (rigidTag _) (notLoopApp rigidLoop) e).elim
    | abs => exact (rigidApp (rigidTag _) _ _ e).elim
    | box =>
      rw [value,subNode] at e
      exact .box (cancel (rigidTag _) (rigidTag _) e).2
    | app a f _ => exact (notRoot s t f (cancel (rigid s t f a) (rigidTag _) e.symm).1).elim
  | app a g _ =>
    have u := rigid s t g a
    cases f with
    | atom => exact (notAtom t u (notLoop s t g) e).elim
    | abs => exact (rigidApp u _ _ e).elim
    | box =>
      simp only [value,sub,subNode] at e
      exact (notRoot s t g (cancel u (rigidTag _) e).1).elim
    | app b f _ =>
      have c := cancel u (rigid s t f b) e
      exact .app c.1 c.2
  | abs =>
    cases f with
    | atom i => exact (hardVar i t _ e.symm).elim
    | box =>
      simp only [value,sub,subNode] at e
      exact (rigidApp (rigidTag _) _ _ e.symm).elim
    | app a f _ => exact (rigidApp (rigid s t f a) _ _ e.symm).elim
    | abs => exact .abs ((wrap_iff 1 _ _).mp e)

theorem mono {d} (h : Fits k p) (w : k ≤ d) : Fits d p := by
  induction p generalizing d k with
  | atom => exact Nat.lt_of_lt_of_le h w
  | box _ l => exact l h w
  | app _ _ l r => exact ⟨l h.1 w,r h.2 w⟩
  | abs _ l => exact l h (Nat.succ_le_succ w)

/-- A match against any closed normal instance forces the same absence
of free names. The induction decreases only on the left. At a node
the new right witness can be arbitrarily large. -/
theorem support (e : Exact Normal s) (t : Tagged 1 σ) (g : Good p) (f : Good q)
    (h : sub σ (value s p) ≈β sub σ (value s q)) (w : Fits k q) : Fits k p := by
  induction g generalizing σ q k with
  | atom =>
    cases decompose t (.atom _) f h
    exact w
  | box j ih =>
    cases decompose t (.box j) f h with
    | box d =>
      rcases (e ..).mp d with l|⟨a,_⟩
      · cases f with
        | box b => exact ih t b l w
      · obtain ⟨u,b,z,r⟩ := parseClass σ a
        exact mono (ih t b r z) (Nat.zero_le k)
  | app a u v l r =>
    cases decompose t (.app a u v) f h with
    | app x y =>
      cases f with
      | app _ b d => exact ⟨l t b x w.1,r t d y w.2⟩
  | abs j ih =>
    cases decompose t (.abs j) f h with
    | abs x =>
      cases f with
      | abs b => exact ih t.lift b x w

theorem normalClass (e : Exact Normal s) (t : Tagged 1 σ) (g : Good p) :
    InClass Normal s (sub σ (value s p)) ↔ Fits 0 p := by
  refine ⟨fun h => ?_,normalMember s σ g⟩
  obtain ⟨q,f,w,a⟩ := parseClass σ h
  exact support e t g f a w

theorem fixedClass {P x} (h : InClass P s x) (σ) : x ≈β sub σ x := by
  obtain ⟨q,c,e⟩ := hasClosed h
  have j := e.inst σ
  rw [fixed c] at j
  exact e.trans j.symm

theorem fixedSupport (e : Exact All s) (t : Tagged 1 σ) (same : ∀ i, σ i = v i → i < k)
    (g : Good p) (h : value s p ≈β sub σ (value s p)) : Fits k p := by
  induction g generalizing k σ with
  | atom i =>
    obtain ⟨_,_,_,l,r⟩ := h
    exact same i ((frozenVar t r).symm.trans (frozenVar taggedId l))
  | box j ih =>
    rw [value,subNode] at h
    have d := (cancel (rigidTag _) (rigidTag _) h).2
    rcases (e ..).mp d with l|⟨a,_⟩
    · exact ih t same l
    · exact ih t same (fixedClass a _)
  | app a g _ l r =>
    have u := rigid s taggedId g a
    rw [subId] at u
    have d := cancel u (rigid s t g a) h
    exact ⟨l t same d.1,r t same d.2⟩
  | abs _ ih =>
    apply ih t.lift _ ((wrap_iff 1 _ _).mp h)
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i =>
      have d := congrArg (sub (one ident)) hi
      simp [ext,subRen,one] at d
      exact Nat.succ_lt_succ (same i d)

theorem fullClass (e : Exact All s) (g : Good p) :
    InClass All s (value s p) ↔ Fits 0 p := by
  refine ⟨fun h => ?_,fun j => memberClosed s (fitsScope _ j)⟩
  exact fixedSupport e (labelsTagged 1) (by simp [labels,tag]) g (fixedClass h _)

/-- Stable also beneath additional binders. The untagged case uses
the identity substitution at every depth. -/
def Law (s : Alphabet) (σ : Env) :=
  (Exact All s ∧ σ = v) ∨ (Exact Normal s ∧ Tagged 1 σ)

theorem Law.tagged (h : Law s σ) : Tagged 1 σ := by
  rcases h with ⟨_,rfl⟩|⟨_,t⟩
  · exact taggedId
  · exact t

theorem Law.lift (h : Law s σ) : Law s (ext σ) := by
  rcases h with ⟨e,rfl⟩|⟨e,t⟩
  · exact .inl ⟨e,by funext i; cases i <;> rfl⟩
  · exact .inr ⟨e,t.lift⟩

theorem Law.box (h : Law s σ) (g : Good p) (f : Good q) :
    H s 0 (sub σ (value s p)) ≈β H s 0 (sub σ (value s q)) ↔
    sub σ (value s p) ≈β sub σ (value s q) ∨ Fits 0 p ∧ Fits 0 q := by
  rcases h with ⟨e,rfl⟩|⟨e,t⟩
  · rw [subId,subId,e,fullClass e g,fullClass e f]
  · rw [e,normalClass e t g,normalClass e t f]

theorem transport {s' τ} (a : Law s σ) (b : Law s' τ) (g : Good p) (f : Good q)
    (h : sub σ (value s p) ≈β sub σ (value s q)) :
    sub τ (value s' p) ≈β sub τ (value s' q) := by
  induction g generalizing σ τ q with
  | atom =>
    cases decompose a.tagged (.atom _) f h
    exact .refl _
  | box j ih =>
    cases decompose a.tagged (.box j) f h with
    | box d =>
      cases f with
      | box k =>
        simp only [value,subNode]
        apply (Conv.refl (tag 0)).app
        apply (b.box j k).mpr
        exact ((a.box j k).mp d).imp (ih a b k) id
  | app c u w l r =>
    cases decompose a.tagged (.app c u w) f h with
    | app x y =>
      cases f with
      | app _ j k => exact (l a b j x).app (r a b k y)
  | abs j ih =>
    cases decompose a.tagged (.abs j) f h with
    | abs x =>
      cases f with
      | abs k => exact (ih a.lift b.lift k x).abs

theorem coincidence {s' : Alphabet} (a : Exact All s) (b : Exact Normal s')
    {n p q} (g : Input (n+1) p) (f : Input (n+1) q) :
    Solves (wrap (n+1) p) (wrap (n+1) q) (reader s) ↔
    sub (taggedRow n (reader s') (readerClosed _) 1).val p ≈β
      sub (taggedRow n (reader s') (readerClosed _) 1).val q := by
  obtain ⟨u,j,l⟩ := parseRow g
  obtain ⟨w,k,r⟩ := parseRow f
  have e : Law s v := .inl ⟨a,rfl⟩
  have d : Law s' (labels 1) := .inr ⟨b,labelsTagged _⟩
  have law := Iff.intro (transport e d j k) (transport d e j k)
  rw [subId,subId] at law
  rw [Probe.originalRow,changeSides (l s) (r s),law]
  simpa only [subSub,taggedRow] using
    (changeSides ((l s').inst (labels 1)) ((r s').inst (labels 1))).symm

end FrontierResearch.Hierarchy.Quotient
