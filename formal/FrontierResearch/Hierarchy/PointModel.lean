import FrontierResearch.Hierarchy.PointHistory

/-! A closed model reflects equality back to its target and preserves
any listed identities between nodes. Tails can occur in a sample.
Locals must be bound inside each of its arguments. -/
namespace FrontierResearch.Hierarchy.Ground
open T Commands Rows Trace Budget Layer Program Realizers
open Hierarchy.Quotient (Form Good Active value node subNode makeRules)
local infixl:72 " ⬝ " => T.ap

variable {c : Frame} {d : Nat} {p q : Form} {σ : Env} {x : T}

def meaning (x : T) : Form → T
  | .atom i => v i
  | .abs p => lam (meaning x p)
  | .app p q => meaning x p ⬝ meaning x q
  | .box p => x ⬝ meaning x p

theorem seeBox {y z} (h : Sees c d .term y (mark z)) :
    Sees c d .term (node c.abc y) (mark (c.x ⬝ z)) := by
  have g : plus (mark (c.x ⬝ z)) (owed c d 0) = mark (c.x ⬝ z) := by
    funext i
    simp [plus,owed]
  apply Sees.box
  rw [← g]
  exact .f h .g

theorem interpret (cx : Closed c.x) (g : Good p) (t : Tagged 1 σ)
    (ρ : Nat → Nat) (f : ∀ i, σ i = tags d (ρ i)) :
    Sees c d .term (sub σ (value c.abc p)) (mark (ren ρ (meaning c.x p))) := by
  induction g generalizing σ d ρ with
  | atom i =>
    simp only [value,meaning,ren,sub,f]
    exact .atom _
  | app a h _ l r =>
    exact .app (Quotient.rigid c.abc t h a) (l t ρ f) (r t ρ f)
  | abs _ ih =>
    apply Sees.abs
    apply ih t.lift (up ρ)
    intro i
    cases i with
    | zero => rfl
    | succ i => simp only [tags,up,ext,f]
  | box _ ih =>
    rw [value,subNode,meaning,ren,fixedRen cx]
    exact seeBox (ih t ρ f)

theorem seeTarget (cx : Closed c.x) (g : Good p) (d) :
    Sees c d .term (sub (labels 1) (value c.abc p)) (mark (over d (meaning c.x p))) :=
  interpret cx g (labelsTagged 1) (fun i => i+d) (fun i => (tailTag d i).symm)

/-- Emit a literal command tree with the gate at slot d.
Every external name is already a tag, even below binders. -/
def emit : Nat → Form → T
  | d,.atom i => tags d i
  | d,.abs p => lam (emit (d+1) p)
  | d,.app p q => emit d p ⬝ emit d q
  | d,.box p => tag 0 ⬝ runH (v d) (num 0) (emit d p)

theorem tagFixed (low : ∀ i, i < d → σ i = v i) (i) :
    sub σ (tags d i) = tags d i := by
  by_cases l : i < d
  · have same : tags d i = v i := by
      clear low
      induction d generalizing i with
      | zero => omega
      | succ d ih =>
        cases i with
        | zero => rfl
        | succ i => simp [tags,ext,ih i (Nat.lt_of_succ_lt_succ l)]
    rw [same,sub,low i l]
  · obtain ⟨j,rfl⟩ : ∃ j, i = j+d := ⟨i-d,by omega⟩
    rw [tailTag]
    exact fixed (tagClosed _) _

theorem emitAt (t) (low : ∀ i, i < d → σ i = v i) (gate : σ d = Budget.gate t) (p) :
    sub σ (emit d p) = sub (tags d) (value (alphabet t) p) := by
  induction p generalizing d σ with
  | atom i => exact tagFixed low i
  | box _ ih =>
    rw [emit,value,sub,fixed (tagClosed 0),subRunH,sub,gate,fixed (numClosed _),ih low gate,subNode]
    rfl
  | app _ _ l r => rw [emit,value,sub,sub,l low gate,r low gate]
  | abs _ ih =>
    rw [emit,value,sub,sub]
    congr 1
    apply ih (d:=d+1)
    · intro i h
      cases i with
      | zero => rfl
      | succ i => simp [ext,low i (Nat.lt_of_succ_lt_succ h)]
    · rw [ext,gate,fixedRen (gateData _).1]

theorem emitted (t p) :
    run (emit 0 p) (Budget.gate t) = sub (labels 1) (value (alphabet t) p) :=
  emitAt t (d:=0) (σ:=fun _ => Budget.gate t) (by intros; omega) rfl p

/-- A list of pairs with true node equations in the original model.
The two maps output the finite literal templates. -/
structure ListOf (x : T) where
  l : Nat → Form
  r : Nat → Form
  good : ∀ i, Good (l i) ∧ Good (r i)
  eq : ∀ i, x ⬝ meaning x (l i) ≈β x ⬝ meaning x (r i)
  left : Maps (fun i => emit 0 (l i))
  right : Maps (fun i => emit 0 (r i))

def taggedValue (s : Alphabet) (p : Form) := sub (labels 1) (value s p)

def Reflects (x : T) (s : Alphabet) := ∀ p q, Good p → Good q →
    taggedValue s p ≈β taggedValue s q → meaning x p ≈β meaning x q

def Keeps (s : Alphabet) (p q : Form) :=
  node s (taggedValue s p) ≈β node s (taggedValue s q)

theorem model (cx : Closed x) (l : ListOf x) :
    ∃ s, Reflects x s ∧ ∀ i, Keeps s (l.l i) (l.r i) := by
  obtain ⟨t,r⟩ := makeRules l.left l.right
  let s := alphabet t
  let c : Frame := ⟨x,s,fun i => x ⬝ meaning x (l.l i)⟩
  have h : Rules s (fun i => taggedValue s (l.l i)) (fun i => taggedValue s (l.r i)) := by
    simpa only [taggedValue,s,emitted] using r
  have ok : Valid c (fun i => taggedValue s (l.l i)) (fun i => taggedValue s (l.r i)) := by
    intro d i
    refine ⟨⟨_,seeTarget (c:=c) cx (l.good i).1 d,?_⟩,⟨_,seeTarget (c:=c) cx (l.good i).2 d,?_⟩⟩
    · simp only [c,over,ren,fixedRen cx]
      exact .refl _
    · have y := (l.eq i).symm.map (over d) (fun g => g.rename _)
      simpa only [c,over,ren,fixedRen cx] using y
  refine ⟨s,?_,fun i => (Conv.refl _).app (h.identify i)⟩
  intro p q a b e
  have g := reflect (c:=c) h ok (seeTarget (c:=c) cx a 0) (seeTarget (c:=c) cx b 0) e
  rwa [overZero,overZero] at g

structure Entry (x : T) where
  l : Form
  r : Form
  good : Good l ∧ Good r
  eq : x ⬝ meaning x l ≈β x ⬝ meaning x r

def Satisfies (s : Alphabet) (ls : List (Entry x)) := ∀ e ∈ ls, Keeps s e.l e.r

theorem prepend {f : Nat → T} (t : T) (h : Maps f) :
    Maps (fun i => Program.choose i t f) :=
  arg.test (litTree t).const h.given.const

theorem entries (ls : List (Entry x)) :
    ∃ f : Nat → Entry x, Maps (fun i => emit 0 (f i).l) ∧ Maps (fun i => emit 0 (f i).r) ∧
      ∀ e ∈ ls, ∃ i, f i = e := by
  induction ls with
  | nil =>
    let e : Entry x := ⟨.atom 0,.atom 0,⟨.atom _,.atom _⟩,.refl _⟩
    exact ⟨fun _ => e,(litTree _).const,(litTree _).const,by simp⟩
  | cons e es ih =>
    obtain ⟨f,l,r,h⟩ := ih
    let g (i) := Program.choose i e f
    have use (v : Entry x → T) (j : Maps (fun i => v (f i))) : Maps (fun i => v (g i)) := by
      have a : (fun i => v (g i)) = (fun i => Program.choose i (v e) (fun i => v (f i))) := by
        funext i; cases i <;> rfl
      rw [a]
      exact prepend _ j
    refine ⟨g,use (fun z => emit 0 z.l) l,use (fun z => emit 0 z.r) r,?_⟩
    intro a b
    rcases List.mem_cons.mp b with rfl|j
    · exact ⟨0,rfl⟩
    obtain ⟨i,rfl⟩ := h _ j
    exact ⟨i+1,rfl⟩

theorem finite (cx : Closed x) (ls : List (Entry x)) : ∃ s, Reflects x s ∧ Satisfies s ls := by
  obtain ⟨f,l,r,h⟩ := entries ls
  let a : ListOf x := ⟨fun i => (f i).l,fun i => (f i).r,fun _ => (f _).good,fun _ => (f _).eq,l,r⟩
  obtain ⟨s,t,j⟩ := model cx a
  refine ⟨s,t,?_⟩
  intro e b
  obtain ⟨i,rfl⟩ := h _ b
  exact j i

end FrontierResearch.Hierarchy.Ground
