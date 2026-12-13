import FrontierResearch.Graph

/-! Label *syntax*, not beta classes. A deterministic traversal records all
applications that have become independent of the enclosing local binders. -/
namespace FrontierResearch.Graph
open T Diagram Observe Universal
local infixl:72 " ⬝ " => T.ap

def down (d : Nat) (t : T) := ren (· - d) t

/-- Drop and restore the local context to test for a dependency. -/
def readKey (d : Nat) (t u : T) : Option Nat :=
  match t with
  | v i => if d ≤ i ∧ u = ren (· + d) (down d u) then some (i-d) else none
  | _ => none

structure Part where
  term : T
  edges : List Edge

def joinParts (d : Nat) (p : T) (a b : Part) : Part :=
  let es := a.edges ++ b.edges
  match readKey d a.term b.term with
  | none => ⟨a.term ⬝ b.term, es⟩
  | some i =>
    let j := number (down d p)
    ⟨v (j+d), ⟨i,down d b.term,j⟩ :: es⟩

def build (d : Nat) : T → Part
  | v i => ⟨if i < d then v i else v (number (v (i-d))+d), []⟩
  | lam p =>
    let a := build (d+1) p
    ⟨lam a.term, a.edges⟩
  | ap p q => joinParts d (p ⬝ q) (build d p) (build d q)

def root (p : T) : Nat :=
  match (build 0 p).term with
  | v i => i
  | _ => 0

def inputs (s : Env) : Env := fun i => s (number (v i))

/-- A left inverse used only to prove soundness. It never runs in build. -/
noncomputable def originalTerm (i : Nat) : T := by
  classical
  exact if e : ∃ x, number x = i then Classical.choose e else ident

@[simp] theorem originalNumber (p) : originalTerm (number p) = p := by
  have e : ∃ t, number t = number p := ⟨p,rfl⟩
  unfold originalTerm
  rw [dif_pos e]
  exact numberInj (Classical.choose_spec e)

theorem downShift (d t) : down d (ren (· + d) t) = t := by
  rw [down,renRen]
  exact renSame (by intros; omega)

theorem keySome {d t u i} (e : readKey d t u = some i) :
    t = v (i+d) ∧ u = ren (· + d) (down d u) := by
  cases t with
  | ap | lam => contradiction
  | v j =>
    simp only [readKey] at e
    split at e
    · rename_i h
      obtain rfl := Option.some.inj e
      exact ⟨congrArg v (Nat.sub_add_cancel h.1).symm,h.2⟩
    · contradiction

theorem keyNone {d t u} (e : readKey d t u = none) (i) (eq : t = v i) (hi : d ≤ i) :
    Local d u := by
  subst t
  apply Classical.byContradiction
  intro no
  have lower : u = ren (· + d) (down d u) := by
    rw [down,renRen]
    exact (renSame (fun j hj => Nat.sub_add_cancel
      (Nat.le_of_not_gt fun lt => no ⟨j,lt,hj⟩))).symm
  simp only [readKey, if_pos (And.intro hi lower)] at e
  contradiction

/-- Syntax invariants prevent a later collapse from hiding local variables.
The two semantics are simultaneous: expand labels to the original syntax,
or replay the calculation in an arbitrary model of the edges. -/
structure Checked (d : Nat) (p : T) (a : Part) : Prop where
  normal : Normal a.term
  clean : EtaFree a.term
  plain : Shape d a.term
  head : Head p → Head a.term
  vars : ∀ i, i < d → Occurs i p → Occurs i a.term
  reflects : ∀ i, i < d → a.term = v i → p = v i
  last : ∀ i, i < d → ∀ f, a.term = f ⬝ v i → ∃ g, p = g ⬝ v i ∧ (Occurs i g → Occurs i f)
  good : Good a.edges
  literal : Holds a.edges originalTerm
  expand : sub (under d originalTerm) a.term = p
  replay : ∀ s, Holds a.edges s → sub (under d (inputs s)) p ≈β sub (under d s) a.term

theorem variableChecked (d i) : Checked d (v i) (build d (v i)) := by
  rw [build]
  split
  · rename_i h
    refine ⟨trivial,trivial,trivial,id,fun _ _ o => o,fun _ _ e => e,by intros; contradiction,
      by simp [Good],by simp [Holds],localSlot _ h,?_⟩
    intro s _
    simp only [sub,localSlot _ h]
    exact .refl _
  · rename_i h
    obtain ⟨j,rfl⟩ : ∃ j, i = j+d := ⟨i-d,(Nat.sub_add_cancel (by omega)).symm⟩
    rw [Nat.add_sub_cancel]
    refine ⟨trivial,trivial,trivial,by simp [Head],?_,?_,by intros; contradiction,
      by simp [Good],by simp [Holds],?_,?_⟩
    · simp only [Occurs]; intros; omega
    · simp only [v.injEq]; intros; omega
    · simp only [sub,lifted,originalNumber,ren]
    · intro s _
      simp only [sub,lifted,inputs]
      exact .refl _

theorem abstractionChecked {d p a} (e : EtaFree (lam p)) (j : Checked (d+1) p a) :
    Checked d (lam p) ⟨lam a.term, a.edges⟩ := by
  refine ⟨j.normal,?_,j.plain,fun h => (h _ rfl).elim,
    fun i hi => j.vars (i+1) (by omega),by intros; contradiction,by intros; contradiction,
    j.good,j.literal,congrArg lam j.expand,fun s h => (j.replay s h).abs⟩
  apply (etaAbs _).mpr
  refine ⟨j.clean,fun f eq => ?_⟩
  obtain ⟨g,h,x⟩ := j.last 0 (Nat.zero_lt_succ _) f eq
  exact x (((etaAbs p).mp e).2 g h)

theorem both {α : Type} {P : α → Prop} {a b : List α}
    (h : ∀ i ∈ a, P i) (g : ∀ i ∈ b, P i) : ∀ i ∈ a ++ b, P i :=
  fun i hi => (List.mem_append.mp hi).elim (h i) (g i)

theorem splitHolds {s a b} (h : Holds (a ++ b) s) : Holds a s ∧ Holds b s :=
  ⟨fun e he => h e (List.mem_append_left _ he),fun e he => h e (List.mem_append_right _ he)⟩

theorem keyLower {d u} (eq : u = ren (· + d) (down d u)) (nf : Normal u)
    (ef : EtaFree u) (sh : Shape d u) :
    ¬ Local d u ∧ Normal (down d u) ∧ EtaFree (down d u) ∧ Shape 0 (down d u) := by
  have no : ¬ Local d u := by
    rintro ⟨i,hi,o⟩
    rw [eq] at o
    obtain ⟨j,_,v⟩ := occPre o
    omega
  refine ⟨no,renNormal nf _,freeRen ef _,?_⟩
  rw [eq] at sh
  exact pullShape sh (by intros; omega)

theorem applicationChecked {d p q a b} (hp : Head p)
    (j : Checked d p a) (k : Checked d q b) :
    Checked d (p ⬝ q) (joinParts d (p ⬝ q) a b) := by
  have good : Good (a.edges ++ b.edges) := both j.good k.good
  have lit : Holds (a.edges ++ b.edges) originalTerm := both j.literal k.literal
  have expand : sub (under d originalTerm) (a.term ⬝ b.term) = p ⬝ q := by
    rw [sub,j.expand,k.expand]
  have play (s) (hs : Holds (a.edges ++ b.edges) s) :
      sub (under d (inputs s)) (p ⬝ q) ≈β sub (under d s) (a.term ⬝ b.term) :=
    (j.replay s (splitHolds hs).1).app (k.replay s (splitHolds hs).2)
  unfold joinParts
  cases e : readKey d a.term b.term with
  | none =>
    refine ⟨⟨j.head hp,j.normal,k.normal⟩,⟨j.clean,k.clean⟩,
      ⟨j.plain,k.plain,keyNone e⟩,by simp [Head],fun i hi =>
        Or.imp (j.vars i hi) (k.vars i hi),by intros; contradiction,?_,good,lit,expand,play⟩
    intro i hi f z
    obtain ⟨left,right⟩ := ap.inj z
    subst f
    exact ⟨p,congrArg (ap p) (k.reflects _ hi right),j.vars i hi⟩
  | some i =>
    obtain ⟨f,x⟩ := keySome e
    obtain ⟨no,nf,ef,sh⟩ := keyLower x k.normal k.clean k.plain
    let w := down d b.term
    let out := number (down d (p ⬝ q))
    let edge : Edge := ⟨i,w,out⟩
    have form : ren (· + d) (originalTerm i ⬝ sub originalTerm w) = p ⬝ q := by
      rw [f,x,sub,sub,lifted,liftSub] at expand
      exact expand
    have dest : originalTerm out = originalTerm i ⬝ sub originalTerm w := by
      unfold out
      rw [originalNumber,← form,downShift]
    have edgeOK : edge.Holds originalTerm := by
      change _ ≈β originalTerm out
      rw [dest]
      exact .refl _
    change Checked d (p ⬝ q) ⟨v (out+d),edge :: (a.edges ++ b.edges)⟩
    refine ⟨trivial,trivial,trivial,by simp [Head],?_,?_,by intros; contradiction,?_,?_,?_,?_⟩
    · intro l hl o
      rcases o with left | right
      · have z := j.vars l hl left
        rw [f] at z
        change l = i+d at z
        omega
      · exact (no ⟨l,hl,k.vars _ hl right⟩).elim
    · simp only [v.injEq]; intros; omega
    · intro t ht
      exact (List.mem_cons.mp ht).elim (fun h => h.symm ▸ (show edge.Good from ⟨nf,ef,sh⟩)) (good t)
    · intro t ht
      exact (List.mem_cons.mp ht).elim (fun h => h.symm ▸ edgeOK) (lit t)
    · change under d originalTerm (out+d) = _
      rw [lifted,dest,form]
    · intro s hs
      have step : s i ⬝ sub s w ≈β s out := hs edge (by simp)
      apply Conv.trans (play s (fun t ht => hs t (List.mem_cons_of_mem _ ht)))
      change _ ≈β under d s (out+d)
      rw [f,x,sub,sub,lifted,lifted,liftSub]
      exact step.map (ren (· + d)) (fun z => z.rename _)

theorem checked {d p} (n : Normal p) (e : EtaFree p) : Checked d p (build d p) := by
  induction p generalizing d with
  | v i => exact variableChecked d i
  | lam p ih => exact abstractionChecked e (ih n e.1)
  | ap p q l r => exact applicationChecked n.1 (l n.2.1 e.1) (r n.2.2 e.2)


theorem checkedRoot {p} (h : Neutral p) (e : EtaFree p) :
    (build 0 p).term = v (root p) := by
  have j := checked (d:=0) h.2 e
  obtain ⟨i,z⟩ := labelOnly ⟨j.head h.1,j.normal⟩ j.plain
  unfold root
  rw [z]

def edges (p : T) : List Edge := (build 0 p).edges

theorem rootOriginal {p} (h : Neutral p) (e : EtaFree p) :
    originalTerm (root p) = p := by
  have j := (checked (d:=0) h.2 e).expand
  rw [checkedRoot h e] at j
  exact j

theorem rootReplay {p s} (h : Neutral p) (e : EtaFree p) (a : Holds (edges p) s) :
    sub (inputs s) p ≈β s (root p) := by
  have j := (checked (d:=0) h.2 e).replay s a
  rw [checkedRoot h e] at j
  exact j

theorem Holds.inst {es s} (h : Holds es s) (a : Env) :
    Holds es (fun i => sub a (s i)) := by
  intro e he
  have x : s e.src ⬝ sub s e.arg ≈β s e.dst := h e he
  have y := x.inst a
  rw [sub,subSub] at y
  exact y

def graph (p q u w : T) := (edges p ++ edges q) ++ (edges u ++ edges w)

theorem graphGood {p q u w} (a : Normal p ∧ EtaFree p) (b : Normal q ∧ EtaFree q)
    (f : Normal u ∧ EtaFree u) (g : Normal w ∧ EtaFree w) :
    Good (graph p q u w) ∧ Holds (graph p q u w) originalTerm := by
  have i := checked (d:=0) a.1 a.2
  have j := checked (d:=0) b.1 b.2
  have k := checked (d:=0) f.1 f.2
  have l := checked (d:=0) g.1 g.2
  exact ⟨both (both i.good j.good) (both k.good l.good),
    both (both i.literal j.literal) (both k.literal l.literal)⟩


end FrontierResearch.Graph
