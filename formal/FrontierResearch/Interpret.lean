import FrontierResearch.Conservation

/-! Build whole histories. A zero flag denotes literal syntax. A positive
flag denotes the datum to be exposed as W(H₀(datum)). None of these
operations has to decide equality of meanings. -/
namespace FrontierResearch.Commands
open T Budget Trace Diagram Observe Universal Plotkin
local infixl:72 " ⬝ " => T.ap

abbrev Piece := Nat × T

def stamp (z zero x : T) :=
  call z 1 zero x (call z 2 zero ident ident)

def showTerm (z zero : T) (u : Piece) :=
  if u.1 = 0 then u.2 else call z 3 zero (stamp z zero u.2) ident

def extendPiece (z zero : T) (f x : Piece) : Piece :=
  if f.1 = 0 then (0, f.2 ⬝ showTerm z zero x)
  else (1, key (stamp z zero f.2) (showTerm z zero x))

/-- z supplies a protected head at each depth. Later we can put a
variable there, then substitute the actual closed program. -/
def paint (z : Env) (zero : T) (payload : Env) : T → Nat → Piece
  | v i, d => if i < d then (0, v i) else (1, atom (payload (i-d)))
  | lam p, d => (0, lam (showTerm (z (d+1)) zero (paint z zero payload p (d+1))))
  | ap f x, d => extendPiece (z d) zero (paint z zero payload f d) (paint z zero payload x d)

def saved (n : Nat) (σ : Env) : Env := fun i => wrap n (σ i)
def canvas (s : Alphabet) (n : Nat) (σ : Env) :=
  paint (fun _ => start s.source) (s.num 0) (saved n σ)
def expose (s : Alphabet) := showTerm (start s.source) (s.num 0)
def assignment (s : Alphabet) (n : Nat) (σ : Env) : Env :=
  fun i => state s (saved n σ i)

theorem shown (s : Alphabet) (u : Piece) :
    expose s u = if u.1 = 0 then u.2 else W s (H s 0 u.2) := rfl

theorem exposed {s : Alphabet} {n d} {σ : Env} {a b : Env} (r : Rules s a b)
    (cl : ∀ i, Scope n (σ i)) {p} (h : Normal p) :
    sub (under d (assignment s n σ)) p ≈β expose s (canvas s n σ p d) := by
  induction p generalizing d with
  | v i =>
    rw [sub,shown,canvas,paint]
    split
    · rename_i e
      rw [localSlot _ e]
      exact .refl _
    · rename_i e
      obtain ⟨j,rfl⟩ : ∃ j, i = j+d := ⟨i-d,(Nat.sub_add_cancel (by omega)).symm⟩
      have shut : Closed (assignment s n σ j) :=
        stateClosed _ ((scopeWrap ..).mpr (cl j))
      rw [lifted,Nat.add_sub_cancel,fixedRen shut]
      exact .refl _
  | lam p l => exact (l (d:=d+1) h).abs
  | ap f x l m =>
    apply Conv.trans ((l h.2.1 (d:=d)).app (m h.2.2 (d:=d)))
    let u := canvas s n σ f d
    let y := canvas s n σ x d
    change expose s u ⬝ expose s y ≈β expose s (extendPiece (start s.source) (s.num 0) u y)
    rw [shown s u,extendPiece]
    by_cases e : u.1 = 0
    · rw [if_pos e,if_pos e]
      exact .refl _
    · rw [if_neg e,if_neg e]
      exact r.record _ _

theorem reopen {n p} (h : Scope n p) : feed n (wrap n p) v ≈β p := by
  have a := full n p v
  rwa [agree h (q:=v) (fun _ hi => slot hi _ _),subId] at a

theorem namedWrap {c : Context} {p} (h : Scope c.residual p) :
    meaning c (wrap c.residual p) = name p := names.mpr (reopen h)

theorem askScoped {s : Alphabet} {d l i x z} (h : l < 4) (u : Scope d x)
    (g : Scope d z) : Scope d (ask s l i x z) :=
  ⟨⟨⟨⟨⟨bigger (closedStart _) _,bigger (selectorClosed h) _⟩,bigger (s.shut _) _⟩,u⟩,g⟩,
    Nat.zero_lt_succ _⟩

theorem stampScope (s : Alphabet) {d x} (u : Scope d x) : Scope d (H s 0 x) :=
  askScoped (by decide) u (askScoped (by decide) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))

structure Painted (c : Context) (d : Nat) (p t : T) (u : Piece) : Prop where
  scope : Scope d u.2
  literal : u.1 = 0 → Has c d .term u.2 (unit t) ∧ (Head p → Passive u.2 ∧ Local d t)
  data : u.1 ≠ 0 → Has c d .datum u.2 (unit t)

variable {c : Context} {d : Nat} {p t : T} {u : Piece}

theorem Painted.term (h : Painted c d p t u) :
    Has c d .term (expose c.abc u) (unit t) := by
  rw [shown]
  split
  · exact (h.literal ‹_›).1
  · exact .w (.init (h.data ‹_›))

theorem Painted.openScope (h : Painted c d p t u) : Scope d (expose c.abc u) := by
  rw [shown]
  split
  · exact h.scope
  · exact askScoped (by decide) (stampScope _ h.scope) (Nat.zero_lt_succ _)


theorem paintVar (σ : Env) (cl : ∀ i, Scope c.residual (σ i)) (i d) :
    Painted c d (v i) (copyVar σ d i) (canvas c.abc c.residual σ (v i) d) := by
  rw [canvas,paint,copyVar]
  by_cases h : i < d
  · rw [if_pos h,if_pos h]
    exact ⟨h,fun _ => ⟨.var h,fun _ => ⟨trivial,_,h,rfl⟩⟩,fun bad => (bad rfl).elim⟩
  · rw [if_neg h,if_neg h]
    have g : Closed (saved c.residual σ (i-d)) := (scopeWrap ..).mpr (cl _)
    refine ⟨⟨bigger (tagClosed _) _,bigger g _⟩,by intro bad; contradiction,fun _ => ?_⟩
    rw [← namedWrap (c:=c) (cl (i-d))]
    exact .atom g (.refl _)

theorem Painted.abs (h : Painted c (d+1) p t u) (e : EtaFree (lam t)) :
    Painted c d (lam p) (lam t) (0,lam (expose c.abc u)) :=
  ⟨h.openScope,fun _ => ⟨.abs e h.term,fun bad => (bad _ rfl).elim⟩,fun bad => (bad rfl).elim⟩

theorem Painted.app {q y v z} (h : Painted c d p t u) (j : Painted c d q y v)
    (hp : Head p) (ok : Apply d t y z) :
    Painted c d (p ⬝ q) z (extendPiece (start c.abc.source) (c.abc.num 0) u v) := by
  unfold extendPiece
  split
  · obtain ⟨a,b⟩ := h.literal ‹_›
    obtain ⟨l,k,i,o⟩ := b hp
    have ordinary : ∀ n, t = T.v n → d ≤ n → Local d y := by
      rintro n rfl e
      change k = n at o
      omega
    rw [ok.unique (.keep ordinary)]
    exact ⟨⟨h.scope,j.openScope⟩,fun _ => ⟨.app l a j.term,
      fun _ => ⟨l,k,i,.inl o⟩⟩,fun bad => (bad rfl).elim⟩
  · exact ⟨⟨⟨bigger (tagClosed _) _,stampScope _ h.scope⟩,j.openScope⟩,
      by intro bad; contradiction,fun _ => .key (.init (h.data ‹_›)) j.term ok⟩

theorem painted (σ : Env) (cl : ∀ i, Scope c.residual (σ i)) {p} (h : Normal p)
    (e : EtaFree p) (d) : ∃ t, Copy σ d p t ∧
      Painted c d p t (canvas c.abc c.residual σ p d) := by
  induction p generalizing d with
  | v i => exact ⟨_,variableCopy _ _ _,paintVar σ cl _ _⟩
  | lam p l =>
    obtain ⟨_,a,b⟩ := l h e.1 (d+1)
    have g := abstractionCopy e a
    exact ⟨_,g,b.abs g.clean⟩
  | ap p q l m =>
    obtain ⟨_,a,b⟩ := l h.2.1 e.1 d
    obtain ⟨_,i,j⟩ := m h.2.2 e.2 d
    obtain ⟨_,k,u⟩ := applicationCopy h.1 a i
    exact ⟨_,k,b.app j h.1 u⟩

theorem rootValue {σ : Env} {p t} (h : Neutral p) (j : Copy σ 0 p t) :
    t = label 0 (name (sub σ p)) := by
  obtain ⟨i,rfl⟩ := labelOnly ⟨j.head h.1,j.normal⟩ j.plain
  obtain ⟨b,l⟩ := j.link
  have v : sub σ p ≈β val i := (agrees σ p).symm.trans (l b (Nat.le_refl _) val (original b))
  obtain ⟨u,rfl⟩ := j.named i rfl
  rw [names.mpr (v.trans (value u))]
  rfl

theorem history {σ : Env} (cl : ∀ i, Scope c.residual (σ i)) {p} (h : Neutral p)
    (e : EtaFree p) :
    let u := canvas c.abc c.residual σ p 0
    u.1 ≠ 0 ∧ Closed u.2 ∧ ∀ d, Has c d .datum u.2 (unit (label d (name (sub σ p)))) := by
  obtain ⟨_,a,j⟩ := painted σ cl h.2 e 0
  have mode : (canvas c.abc c.residual σ p 0).1 ≠ 0 := by
    intro g
    obtain ⟨_,lt,_⟩ := ((j.literal g).2 h.1).2
    omega
  refine ⟨mode,j.scope,fun d => ?_⟩
  have emb : Emb 0 d (· + d) := ⟨by intros; omega,fun _ => rfl⟩
  have b := (j.data mode).rename emb
  rw [fixedRen j.scope,rootValue h a] at b
  exact b

end FrontierResearch.Commands
