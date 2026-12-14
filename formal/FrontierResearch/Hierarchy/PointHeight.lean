import FrontierResearch.Hierarchy.PointGroundReader
import FrontierResearch.Divergence

/-! Fixed first reading with increasing batches of inert tail tags.
Each finite order sees only finitely many exceptional classes. -/
namespace FrontierResearch.Hierarchy.Columns
open T Rows Trace Candidate Commands Ground
open Hierarchy.Quotient (Form Good Fits value Exact InClass rigid rigidTag decompose subNode)
local infixl:72 " ⬝ " => T.ap

variable {s : Alphabet} {P : T → Prop} {d i j : Nat} {p q : Form} {x y : T}

theorem sameOrder (a : Order i x) (b : Order j y) (e : x ≈β y) : i = j := by
  obtain ⟨t,r,l⟩ := a
  obtain ⟨u,v,h⟩ := b
  have g := l.symm.trans (e.trans h)
  clear l e h
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ => exact (r _ g).elim
  | succ i ih =>
    cases j with
    | zero => exact (v _ g.symm).elim
    | succ j => exact congrArg Nat.succ (ih ((wrap_iff 1 _ _).mp g))

def height : Form → Nat
  | .abs p => height p + 1
  | _ => 0

def batch (d i) := under d (labels (i+1))

theorem tagged (d i) : Tagged 1 (batch d i) := by
  induction d with
  | zero =>
    exact ⟨fun j => .inr ⟨i+1+j,by omega,rfl⟩,(labelsTagged (i+1)).2⟩
  | succ _ ih => exact ih.lift

theorem localName (i) (h : j < d) : batch d i j = v j := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    cases j with
    | zero => rfl
    | succ j => simp [batch,under,ext,show under d (labels (i+1)) j = v j from ih (by omega)]

theorem external (d i j) : batch d i (j+d) = tag (i+1+j) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change ext (batch d i) ((j+d)+1) = _
    rw [ext,ih,fixedRen (tagClosed _)]

def atBatch (s d) (p : Form) (i) := sub (batch d i) (value s p)

theorem here (s i) (h : Fits d p) : atBatch s d p i = value s p :=
  (agree (s:=batch d i) (q:=v) (Quotient.fitsScope s h) (fun _ j => localName i j)).trans (subId _)

theorem orderAt (s d i) (g : Good p) : Order (height p) (atBatch s d p i) := by
  induction g generalizing d with
  | atom j => exact ⟨_,hardVar j (tagged d i),.refl _⟩
  | app a b c => exact ⟨_,rigid s (tagged d i) (.app a b c) trivial,.refl _⟩
  | box j => exact ⟨_,rigid s (tagged d i) (.box j) trivial,.refl _⟩
  | abs _ ih =>
    obtain ⟨t,r,e⟩ := ih (d+1)
    exact ⟨_,r,e.abs⟩

def Thin (P : T → Prop) (s : Alphabet) := ∀ n, ∃ (m : Nat) (f : Env), ∀ x, Order n x →
  InClass P s x → ∃ i, i < m ∧ x ≈β f i

def Apart (f : Env) := ∃ n, ∀ i j, n ≤ i → n ≤ j → f i ≈β f j → i = j

theorem Apart.avoids {f} (h : Apart f) (w : Env) (m : Nat) :
    ∃ n, ∀ i, n ≤ i → ∀ j, j < m → ¬ f i ≈β w j := by
  obtain ⟨k,g⟩ := h
  induction m with
  | zero => exact ⟨0,by intros; omega⟩
  | succ m ih =>
    obtain ⟨n,l⟩ := ih
    by_cases e : ∃ b, k ≤ b ∧ f b ≈β w m
    · obtain ⟨b,j,u⟩ := e
      refine ⟨max n (b+1),?_⟩
      intro i a r t eq
      by_cases z : r < m
      · exact l i (by omega) r z eq
      have : r = m := by omega
      subst r
      have := g i b (by omega) j (eq.trans u.symm)
      omega
    · refine ⟨max n k,?_⟩
      intro i a r t eq
      by_cases z : r < m
      · exact l i (by omega) r z eq
      have : r = m := by omega
      subst r
      exact e ⟨i,by omega,eq⟩

theorem escape (t : Thin P s) (g : Good p) (h : Apart (atBatch s d p)) :
    ∃ n, ∀ i, n ≤ i → ¬ InClass P s (atBatch s d p i) := by
  obtain ⟨m,f,l⟩ := t (height p)
  obtain ⟨n,w⟩ := h.avoids f m
  refine ⟨n,?_⟩
  intro i a e
  obtain ⟨j,y,r⟩ := l _ (orderAt s d i g) e
  exact w i a j y r

theorem varying (e : Exact P s) (t : Thin P s) (g : Good p) (h : ¬ Fits d p) :
    Apart (atBatch s d p) := by
  induction g generalizing d with
  | atom j =>
    obtain ⟨b,rfl⟩ : ∃ b, j = b+d := ⟨j-d,by change ¬j<d at h; omega⟩
    refine ⟨0,?_⟩
    intro i k _ _ u
    simp only [atBatch,value,sub,external] at u
    have w : i+1+b = k+1+b := (labelsTagged 0).2 (by
      have z : labels 0 (i+1+b) ≈β labels 0 (k+1+b) := by simpa [labels] using u
      obtain ⟨_,_,_,l,r⟩ := z
      exact (frozenVar (labelsTagged 0) l).symm.trans (frozenVar (labelsTagged 0) r))
    omega
  | abs _ ih =>
    obtain ⟨n,l⟩ := ih (d:=d+1) h
    exact ⟨n,fun i j a b y => l i j a b ((wrap_iff 1 _ _).mp y)⟩
  | @app p q a b _ l r =>
    by_cases y : Fits d p
    · obtain ⟨n,u⟩ := r (d:=d) (fun g => h ⟨y,g⟩)
      exact ⟨n,fun i j w z f => u i j w z
        (cancel (rigid _ (tagged d i) b a) (rigid _ (tagged d j) b a) f).2⟩
    · obtain ⟨n,u⟩ := l y
      exact ⟨n,fun i j w z f => u i j w z
        (cancel (rigid _ (tagged d i) b a) (rigid _ (tagged d j) b a) f).1⟩
  | box j ih =>
    have a := ih (d:=d) h
    obtain ⟨n,l⟩ := escape t j a
    obtain ⟨m,f⟩ := a
    refine ⟨max n m,?_⟩
    intro i k b z u
    simp only [atBatch,value,subNode] at u
    have w := (e ..).mp (cancel (rigidTag _) (rigidTag _) u).2
    exact f i k (by omega) (by omega) (w.resolve_right (fun g => l i (by omega) g.1))

def Often (r : Nat → Prop) := ∀ n, ∃ i, n ≤ i ∧ r i

theorem Often.imp {r l} (h : Often r) (f : ∀ i, r i → l i) : Often l := by
  intro n
  obtain ⟨i,g,j⟩ := h n
  exact ⟨i,g,f i j⟩

theorem recover (e : Exact P s) (t : Thin P s) (g : Good p) (f : Good q)
    (h : Often fun i => atBatch s d p i ≈β atBatch s d q i) : value s p ≈β value s q := by
  induction g generalizing q d with
  | atom i =>
    obtain ⟨j,_,u⟩ := h 0
    cases decompose (tagged d j) (.atom i) f u
    exact .refl _
  | abs a ih =>
    obtain ⟨j,_,u⟩ := h 0
    cases decompose (tagged d j) (.abs a) f u with
    | abs =>
      cases f with
      | abs b => exact (ih (d:=d+1) b (h.imp fun _ z => (wrap_iff 1 _ _).mp z)).abs
  | app a b c l r =>
    obtain ⟨j,_,u⟩ := h 0
    cases decompose (tagged d j) (.app a b c) f u with
    | app =>
      cases f with
      | app w y z =>
        exact (l (d:=d) y (h.imp fun i v =>
          (cancel (rigid s (tagged d i) b a) (rigid s (tagged d i) y w) v).1)).app
          (r (d:=d) z (h.imp fun i v =>
          (cancel (rigid s (tagged d i) b a) (rigid s (tagged d i) y w) v).2))
  | @box p a ih =>
    obtain ⟨j,_,u⟩ := h 0
    cases decompose (tagged d j) (.box a) f u with
    | @box _ q _ =>
      cases f with
      | box b =>
        by_cases w : Fits d p ∧ Fits d q
        · rw [here s j (p:=.box p) w.1,here s j (p:=.box q) w.2] at u
          exact u
        have miss : ∃ n, ∀ i, n ≤ i →
            ¬ (InClass P s (atBatch s d p i) ∧ InClass P s (atBatch s d q i)) := by
          by_cases l : Fits d p
          · obtain ⟨n,m⟩ := escape t b (varying e t b (fun y => w ⟨l,y⟩))
            exact ⟨n,fun i z y => m i z y.2⟩
          · obtain ⟨n,m⟩ := escape t a (varying e t a l)
            exact ⟨n,fun i z y => m i z y.1⟩
        obtain ⟨n,m⟩ := miss
        have eq : Often fun i => atBatch s d p i ≈β atBatch s d q i := by
          intro k
          obtain ⟨i,y,z⟩ := h (max n k)
          simp only [atBatch,value,subNode] at z
          exact ⟨i,by omega,((e ..).mp (cancel (rigidTag _) (rigidTag _) z).2).resolve_right
            (m i (by omega))⟩
        exact (Conv.refl (tag 0)).app ((e ..).mpr (.inl (ih b eq)))

def Retains (m : Nat) (c : Env) (x : T) := fun z => Closed z ∧ z ⬝ c m ≈β x

theorem fixedFirst {n c} (hc : Markers (n+1) c) (e : Exact P s) (t : Thin P s) :
    Point (Retains n c (Quotient.reader s)) (n+1) c (Quotient.reader s) := by
  intro p q u w a b j k obs
  have transfer (i) :
      let r := taggedRow n (Quotient.reader s) (Quotient.readerClosed s) (i+1)
      sub r.val p ≈β sub r.val q ↔ sub r.val u ≈β sub r.val w := by
    intro r
    obtain ⟨l,cl,h⟩ := Observe.decoder hc
    let z := via l (table (n+1) r.val)
    have cz : Closed z := viaScope cl (tableScope r.property)
    have slot : Reads (n+1) c z r.val := viaReads h _
    have y : z ⬝ c n ≈β Quotient.reader s := by
      apply (slot n (Nat.lt_succ_self _)).trans
      change sub (labels (i+1)) (row n (Quotient.reader s) n) ≈β _
      rw [first (Quotient.readerClosed _),fixed (Quotient.readerClosed _)]
      exact .refl _
    have bit {v w} (f : Input (n+1) v) (g : Input (n+1) w) :
        Solves (normalized c v) (normalized c w) z ↔ sub r.val v ≈β sub r.val w :=
      (Diagram.codes hc f g z).symm.trans (encoded f g slot)
    exact (bit a b).symm.trans ((obs z ⟨cz,y⟩).trans (bit j k))
  have check {p q} (a : Input (n+1) p) (b : Input (n+1) q) :
      sub (row n (Quotient.reader s)) p ≈β sub (row n (Quotient.reader s)) q ↔
      ∀ i, let r := taggedRow n (Quotient.reader s) (Quotient.readerClosed s) (i+1)
           sub r.val p ≈β sub r.val q := by
    constructor
    · intro h i
      simpa only [taggedRow,subSub] using h.inst (labels (i+1))
    · intro h
      obtain ⟨l,y,g⟩ := Quotient.parseRow a
      obtain ⟨r,z,f⟩ := Quotient.parseRow b
      apply (changeSides (g s) (f s)).mpr
      apply recover (d:=0) e t y z
      intro i
      refine ⟨i,Nat.le_refl _,(changeSides ((g s).inst (labels (i+1)))
        ((f s).inst (labels (i+1)))).mp ?_⟩
      simpa only [taggedRow,subSub] using h i
  rw [Probe.originalRow,Probe.originalRow,check a b,check j k]
  exact forall_congr' transfer

end FrontierResearch.Hierarchy.Columns
