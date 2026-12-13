import FrontierResearch.Sharp

namespace FrontierResearch.Sharp
open T

/-- Normal applications have a non-lambda operator. No such instance is Ω. -/
theorem avoidLoop {s k p} (h : Tagged k s) (np : Normal p) : sub s p ≠ loop := by
  intro e
  cases p with
  | v i => rcases h.1 i with ⟨_,a⟩|⟨_,_,a⟩ <;> simp [a,tag,loop,delta] at e
  | lam => contradiction
  | ap f a =>
    have j : sub s f = delta := (ap.inj e).1
    cases f with
    | v i => exact (h.inert i).1 _ j
    | ap => contradiction
    | lam => exact np.1 _ rfl

theorem normalAtom {s k p i} (h : Tagged k s) (np : Normal p)
    (e : s i = sub s p) : v i = p := by
  cases p with
  | v => exact congrArg v (h.2 e)
  | lam => exact ((h.inert i).1 _ e).elim
  | ap =>
    rcases h.1 i with ⟨_,a⟩|⟨_,_,a⟩ <;> rw [a] at e
    · contradiction
    exact (avoidLoop h np.2.1 (ap.inj e.symm).1).elim

theorem reflectNormal {s k p q} (h : Tagged k s) (a : Normal p) (b : Normal q)
    (e : sub s p = sub s q) : p = q := by
  induction p generalizing q s with
  | v => exact normalAtom h b e
  | lam p ih =>
    cases q with
    | v => exact (normalAtom h a e.symm).symm
    | ap => contradiction
    | lam => exact congrArg lam (ih h.lift a b (lam.inj e))
  | ap f t i j =>
    cases q with
    | v => exact (normalAtom h a e.symm).symm
    | lam => contradiction
    | ap => rw [i h a.2.1 b.2.1 (ap.inj e).1, j h a.2.2 b.2.2 (ap.inj e).2]

def HasNF (p : T) := ∃ u, p ≈β u ∧ Normal u

theorem oneTag {p q} (a : HasNF p) (b : HasNF q) (k) :
    p ≈β q ↔ sub (labels k) p ≈β sub (labels k) q := by
  obtain ⟨_,l,nl⟩ := a
  obtain ⟨_,r,nr⟩ := b
  refine ⟨fun h => h.inst _,fun e => ?_⟩
  obtain ⟨_,_,_,x,y⟩ := (changeSides (l.inst _) (r.inst _)).mp e
  cases reflectNormal (labelsTagged k) nl nr ((taggedStill nl x).symm.trans (taggedStill nr y))
  exact l.trans r.symm

/-- The two substitutions still agree on bound variables beneath any binder. -/
structure Pair (s t : Env) : Prop where
  left : Tagged 0 s
  right : Tagged 1 t
  next : ∀ i, (∃ j, s i = v j) ∨ ∃ j, s i = tag j ∧ t i = tag (j+1)

theorem Pair.lift {s t} (h : Pair s t) : Pair (ext s) (ext t) := by
  refine ⟨h.left.lift,h.right.lift,?_⟩
  intro i
  cases i with
  | zero => exact .inl ⟨0,rfl⟩
  | succ i =>
    rcases h.next i with ⟨j,e⟩|⟨j,e,f⟩
    · exact .inl ⟨j+1,by simp [ext,e]⟩
    exact .inr ⟨j,by simp [ext,e,fixedRen (tagClosed j)],
      by simp [ext,f,fixedRen (tagClosed (j+1))]⟩

theorem sameLead {s k} (h : Tagged k s) (p) : lead (sub s p) = lead p := by
  induction p generalizing s with
  | v i => rcases h.1 i with ⟨_,e⟩|⟨_,_,e⟩ <;> simp [e,lead,tag]
  | ap => rfl
  | lam _ ih => exact congrArg Nat.succ (ih h.lift)

theorem pairAtom {s t p i} (h : Pair s t)
    (e : s i = sub s p) (f : t i = sub t p) : v i = p := by
  cases p with
  | v => exact congrArg v (h.left.2 e)
  | lam => exact ((h.left.inert i).1 _ e).elim
  | ap _ a =>
    rcases h.next i with ⟨_,j⟩|⟨k,j,l⟩ <;> rw [j] at e
    · contradiction
    rw [l] at f
    have z := (sameLead h.left a).trans (sameLead h.right a).symm
    rw [← (ap.inj e).2, ← (ap.inj f).2, towerLead, towerLead] at z
    omega

theorem reflectPair {s t p q} (h : Pair s t)
    (e : sub s p = sub s q) (f : sub t p = sub t q) : p = q := by
  induction p generalizing q s t with
  | v => exact pairAtom h e f
  | lam _ ih =>
    cases q with
    | v => exact (pairAtom h e.symm f.symm).symm
    | ap => contradiction
    | lam => exact congrArg lam (ih h.lift (lam.inj e) (lam.inj f))
  | ap _ _ i j =>
    cases q with
    | v => exact (pairAtom h e.symm f.symm).symm
    | lam => contradiction
    | ap => rw [i h (ap.inj e).1 (ap.inj f).1, j h (ap.inj e).2 (ap.inj f).2]

/-- Lift the two matches, then synchronize their source reducts by confluence. -/
theorem reflectLeft {p q} (a : HasNF p)
    (e : sub (labels 0) p ≈β sub (labels 0) q)
    (f : sub (labels 1) p ≈β sub (labels 1) q) : p ≈β q := by
  obtain ⟨u,l,nl⟩ := a
  have matchAt {k} (j : sub (labels k) p ≈β sub (labels k) q) :
      ∃ n v, Run n q v ∧ sub (labels k) v = sub (labels k) u := by
    obtain ⟨_,_,_,x,y⟩ := (l.inst _).symm.trans j
    obtain ⟨_,b,d⟩ := liftRun (labelsTagged k) y
    exact ⟨_,_,b,d.trans (taggedStill nl x)⟩
  obtain ⟨_,_,b,eb⟩ := matchAt e
  obtain ⟨_,_,c,ec⟩ := matchAt f
  obtain ⟨w,r,s⟩ := grid b c
  have pair : Pair (labels 0) (labels 1) :=
    ⟨labelsTagged _,labelsTagged _,fun i => .inr ⟨i,by simp [labels],by simp [labels,Nat.add_comm]⟩⟩
  have eq : w = u := reflectPair pair (taggedStill nl (eb ▸ r.inst (labels 0)))
    (taggedStill nl (ec ▸ s.inst (labels 1)))
  subst w
  exact l.trans (b.cat r).conv.symm

theorem twoTags {p q} (a : HasNF p ∨ HasNF q) :
    p ≈β q ↔ sub (labels 0) p ≈β sub (labels 0) q ∧ sub (labels 1) p ≈β sub (labels 1) q := by
  refine ⟨fun h => ⟨h.inst _,h.inst _⟩,?_⟩
  rintro ⟨e,f⟩
  exact a.elim (fun g => reflectLeft g e f) (fun g => (reflectLeft g e.symm f.symm).symm)


def probe (n : Nat) (d x : T) (k : Nat) := sub (labels k) (test n d x)

theorem probeClosed {x d} (hx : Closed x) (hd : Closed d) (n k) : Closed (probe n d x k) :=
  scopeSub (viaScope hd (rowScope hx n)) (fun _ _ => tagClosed _)

/-- Both probes are fixed before p and q. Only the disjunction needs a normal side. -/
theorem fixedTests {n c x d} (hc : Markers (n+1) c) (hx : Closed x)
    (hd : Closed d) (r : Reads (n+1) c d (markers (n+1))) :
    let s := probe n d x
    (∀ k, Closed (s k)) ∧ ∀ p q, Input (n+1) p → Input (n+1) q →
      let orig := Solves (wrap (n+1) p) (wrap (n+1) q) x
      let encoded := Solves (code (n+1) c (wrap (n+1) p)) (code (n+1) c (wrap (n+1) q))
      let a := HasNF (sub (row n x) p)
      let b := HasNF (sub (row n x) q)
      (a → b → ∀ k, (orig ↔ encoded (s k))) ∧
      (a ∨ b → (orig ↔ encoded (s 0) ∧ encoded (s 1))) := by
  refine ⟨probeClosed hx hd n,fun p q hp hq => ?_⟩
  have j := viaReads r (row n x)
  have atProbe (k) :
      Solves (code (n+1) c (wrap (n+1) p)) (code (n+1) c (wrap (n+1) q)) (probe n d x k) ↔
      sub (labels k) (sub (row n x) p) ≈β sub (labels k) (sub (row n x) q) := by
    have e := changeSides ((readBody hp.1 j).inst (labels k)) ((readBody hq.1 j).inst (labels k))
    simp only [sub,fixed (codeClosed hp.1 hc.closed),fixed (codeClosed hq.1 hc.closed)] at e
    exact e
  have atOrig := (changeSides (residual n p x) (residual n q x)).trans (wrap_iff ..)
  exact ⟨fun a b k => atOrig.trans ((oneTag a b k).trans (atProbe k).symm),
    fun h => atOrig.trans ((twoTags h).trans (and_congr (atProbe 0).symm (atProbe 1).symm))⟩

end FrontierResearch.Sharp
