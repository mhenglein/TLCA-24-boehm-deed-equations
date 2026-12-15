import FrontierResearch.Simple81.Permute

/-! The rigid part of C198. A shift forgets trailing copies of the
chosen argument but keeps the first argument of a fresh head. -/
namespace FrontierResearch.Simple81.Shift
open T Trace Rows Hierarchy.Rotation
local infixl:72 " ⬝ " => T.ap

def datum (d : Nat) := expand d loop
def next (q) := lam (v 0 ⬝ datum q)
def value (q t) := Orbit.seek (next q) t
def packet (q j) := value q (v 0 ⬝ datum j)

theorem shutOfFixed {x} (h : ∀ s, sub s x = x) : Closed x :=
  h (fun _ => ident) ▸ Commands.substituted (σ:=fun _ => ident) (n:=0)
    (by simp [ident]) x

theorem datumClosed (d) : Closed (datum d) := by
  apply shutOfFixed
  intro s
  rw [datum,subExpand,Plotkin.fixedLoop]

theorem nextClosed (q) : Closed (next q) :=
  ⟨Nat.zero_lt_succ _,Plotkin.bigger (datumClosed _) 1⟩

theorem subValue (s q x) : sub s (value q x) = value q (sub s x) := by
  rw [value,Orbit.subSeek,fixed (nextClosed _),value]

theorem congr {x y} (q) (h : x ≈β y) : value q x ≈β value q y :=
  Orbit.congr (.refl _) h

theorem wrapAt {x} (a : Rigid x) (d) : ∃ p, Rigid p ∧ expand d x = wrap d p := by
  induction d generalizing x with
  | zero => exact ⟨_,a,rfl⟩
  | succ d ih =>
    have r : Rigid (wk x) := by
      intro p e
      have k := e.inst (one ident)
      rw [dropWk] at k
      exact a _ k
    obtain ⟨p,h,e⟩ := ih (rigidApp r (v 0))
    exact ⟨p,h,congrArg lam e⟩

theorem depth {d e} (h : datum d ≈β datum e) : d = e := by
  obtain ⟨_,a,l⟩ := wrapAt rigidLoop d
  obtain ⟨_,b,r⟩ := wrapAt rigidLoop e
  unfold datum at h
  rw [l,r] at h
  exact (Candidate.depth a b h).1

theorem nextApp (q t) : next q ⬝ t ≈β t ⬝ datum q := by
  apply Conv.trans (beta ..)
  rw [sub,fixed (datumClosed _)]
  exact .refl _

theorem advance (q x) : value q x ≈β value q (x ⬝ datum q) :=
  (Orbit.advance ..).trans (congr q (nextApp ..))

theorem unbind (d x a) : expand (d+1) x ⬝ a ≈β expand d (x ⬝ a) := by
  apply Conv.trans (beta ..)
  rw [subExpand,sub,dropWk]
  exact .refl _

theorem forget (q d x) : value q (expand d x) ≈β value q x := by
  induction d generalizing x with
  | zero => exact .refl _
  | succ d ih =>
    exact (advance ..).trans ((congr _ (unbind ..)).trans ((ih _).trans (advance ..).symm))

theorem forgetApp (q d x a) :
    value q (expand d x ⬝ a) ≈β value q (x ⬝ a) := by
  cases d with
  | zero => exact .refl _
  | succ => exact (congr _ (unbind ..)).trans (forget ..)

inductive Trail (i d : Nat) : T → Prop
  | head : Trail i d (v i ⬝ datum d)
  | more {x} (t) : Trail i d x → Trail i d (x ⬝ t)

variable {i j d e : Nat} {x y : T}

theorem Trail.rigid (h : Trail i d x) : Rigid x := by
  induction h with
  | head => exact rigidApp (rigidVar _) _
  | more _ _ ih => exact rigidApp ih _

theorem Trail.notVar (h : Trail i d x) (m) : ¬x ≈β v m := by
  have f {r t} (g : Rigid r) : ¬r ⬝ t ≈β v m := by
    rintro ⟨_,_,_,a,b⟩
    obtain ⟨_,_,rfl,_⟩ := Rows.peel g a
    have q {z n} (j : Run n (v m) z) : z = v m := by
      induction n with
      | zero => cases j; rfl
      | succ _ ih => cases j with | step s u => cases s; exact ih u
    cases q b
  cases h with
  | head => exact f (rigidVar _)
  | more _ a => exact f a.rigid

theorem Trail.injective (h : Trail i d x) (g : Trail j e y) (c : x ≈β y) :
    i = j ∧ d = e := by
  induction h generalizing y with
  | head =>
    cases g with
    | head =>
      obtain ⟨a,b⟩ := cancel (rigidVar _) (rigidVar _) c
      exact ⟨T.v.inj (uniqueNF trivial trivial a),depth b⟩
    | more _ h => exact (h.notVar _ (cancel (rigidVar _) h.rigid c).1.symm).elim
  | more _ h ih =>
    cases g with
    | head => exact (h.notVar _ (cancel h.rigid (rigidVar _) c).1).elim
    | more _ j => exact ih j (cancel h.rigid j.rigid c).1

theorem trailIter (i d q n) :
    ∃ t, Trail i d t ∧ iter (next q) (v i ⬝ datum d) n ≈β t := by
  induction n with
  | zero => exact ⟨_,.head,.refl _⟩
  | succ n ih =>
    obtain ⟨_,j,a⟩ := ih
    exact ⟨_,.more (datum q) j,(nextApp ..).trans (a.app (.refl _))⟩

theorem visible {q} (h : value q (v i ⬝ datum d) ≈β value q (v j ⬝ datum e)) :
    i = j ∧ d = e := by
  obtain ⟨m,n,g⟩ := (Orbit.kernel ..).mp h
  obtain ⟨_,a,l⟩ := trailIter i d q m
  obtain ⟨_,b,r⟩ := trailIter j e q n
  exact a.injective b (l.symm.trans (g.trans r))

theorem packetApart {q} (c : Closed x) : ¬packet q d ≈β x := by
  intro h
  have j := h.inst (fun _ => v 1)
  rw [packet,subValue,sub,fixed (datumClosed _),fixed c] at j
  have r : 0 = 1 := (visible (h.trans j.symm)).1
  contradiction

end FrontierResearch.Simple81.Shift
