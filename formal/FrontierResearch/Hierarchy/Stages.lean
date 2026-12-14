import FrontierResearch.Semidecision.Verify

/-! An infinite sequence of closed constant functions may be
nonperiodic. No equality test between its states is used here. -/
namespace FrontierResearch.Hierarchy
open T Rows Probe Candidate Plotkin
local infixl:72 " ⬝ " => T.ap

structure Stream (a : Nat → T) : Prop where
  closed : ∀ i, Closed (a i)
  unfoldAt : ∀ i, a i ≈β lam (a (i+1))

inductive Rest (a : Nat → T) : T → Prop where
  | atom (i) : Rest a (v i)
  | cell (i) : Rest a (a i)
  | app {p q} : Hard p → Rest a p → Rest a q → Rest a (p ⬝ q)
  | abs {p} : Rest a p → Rest a (lam p)

theorem consume {a} (h : Stream a) (i x) : a i ⬝ x ≈β a (i+1) := by
  refine ((h.unfoldAt i).app (.refl _)).trans ?_
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [fixed (h.closed _)]
  exact .refl _

theorem simplify {m p a} {s : Env} (d : Stream a) (j : Normal p) (k : Scope m p)
    (h : ∀ i, i < m → (∃ l, s i = v l) ∨ ∃ l, s i = a l) :
    ∃ u, sub s p ≈β u ∧ Rest a u ∧ (Head p → Hard u ∨ ∃ l, u = a l) := by
  induction p generalizing s m with
  | v i =>
    refine ⟨s i,.refl _,?_⟩
    rcases h i k with ⟨l,e⟩|⟨l,e⟩
    · rw [e]
      exact ⟨.atom _,fun _ => .inl (hardVar _)⟩
    · rw [e]
      exact ⟨.cell _,fun _ => .inr ⟨_,rfl⟩⟩
  | lam _ ih =>
    have lift (i) (e : i < m+1) : (∃ l, ext s i = v l) ∨ ∃ l, ext s i = a l := by
      cases i with
      | zero => exact .inl ⟨0,rfl⟩
      | succ i =>
        rcases h i (by omega) with ⟨l,g⟩ | ⟨l,g⟩
        · exact .inl ⟨l+1,by simp [ext,g]⟩
        · exact .inr ⟨l,by rw [ext,g,fixedRen (d.closed l)]⟩
    obtain ⟨u,e,f,_⟩ := ih j k lift
    exact ⟨_,e.abs,.abs f,fun hp => (hp _ rfl).elim⟩
  | ap p q ih it =>
    obtain ⟨u,e,f,b⟩ := ih j.2.1 k.1 h
    obtain ⟨z,l,g,_⟩ := it j.2.2 k.2 h
    rcases b j.1 with r | ⟨i,rfl⟩
    · exact ⟨_,e.app l,.app r f g,fun _ => .inl (fun {_ _} t => rigidApp (r t) _)⟩
    · exact ⟨_,(e.app l).trans (consume d _ _),.cell _,fun _ => .inr ⟨_,rfl⟩⟩

theorem noLoop {a s k p} (d : Stream a) (t : Tagged k s) (h : Rest a p) :
    ¬ sub s p ≈β loop := by
  have same {n q} (g : Run n loop q) : q = loop := by
    induction n with
    | zero => cases g; rfl
    | succ _ ih =>
      cases g with
      | step e r => rw [loopStill e] at r; exact ih r
  intro e
  cases h with
  | atom i =>
    obtain ⟨_,_,_,l,r⟩ := e
    exact Sharp.avoidLoop (p:=v i) t trivial ((frozenVar t l).symm.trans (same r))
  | cell i =>
    rw [fixed (d.closed _)] at e
    exact rigidLoop _ (e.symm.trans (d.unfoldAt _))
  | abs => exact rigidLoop _ e.symm
  | app b _ _ =>
    obtain ⟨_,_,_,l,r⟩ := e
    obtain ⟨_,_,eq,j,_⟩ := Rows.peel (b t) l
    have x := (ap.inj (eq.symm.trans (same r))).1
    rw [x] at j
    exact b t _ j

theorem atVar {a s k p i} (d : Stream a) (t : Tagged k s) (h : Rest a p)
    (e : sub s p ≈β s i) : p ≈β v i := by
  cases h with
  | atom j =>
    obtain ⟨_,_,_,l,r⟩ := e
    rw [t.2 ((frozenVar t l).symm.trans (frozenVar t r))]
    exact .refl _
  | cell j =>
    rw [fixed (d.closed _)] at e
    exact (hardVar i t _ (e.symm.trans (d.unfoldAt _))).elim
  | abs => exact (hardVar i t _ e.symm).elim
  | app b f _ =>
    rcases t.1 i with ⟨_,u⟩|⟨_,_,u⟩ <;> rw [u] at e
    · exact (Reuse.appVar (b t) e).elim
    · exact (noLoop d t f (cancel (b t) rigidLoop e).1).elim

theorem atCell {a s k p} (d : Stream a) (t : Tagged k s) (h : Rest a p)
    (i : Nat) (e : sub s p ≈β a i) : p ≈β a i := by
  induction h generalizing s i with
  | atom j => exact (hardVar j t _ (e.trans (d.unfoldAt _))).elim
  | cell j => rwa [fixed (d.closed _)] at e
  | app b => exact (rigidApp (b t) _ _ (e.trans (d.unfoldAt _))).elim
  | abs _ ih =>
    have c := (wrap_iff 1 _ _).mp (e.trans (d.unfoldAt i))
    exact (ih t.lift _ c).abs.trans (d.unfoldAt i).symm

theorem reflect {a s k p q} (d : Stream a) (t : Tagged k s) (h : Rest a p)
    (j : Rest a q) (e : sub s p ≈β sub s q) : p ≈β q := by
  induction h generalizing s q with
  | atom => exact (atVar d t j e.symm).symm
  | cell i =>
    rw [fixed (d.closed i)] at e
    exact (atCell d t j _ e.symm).symm
  | app b x y f g =>
    cases j with
    | atom => exact atVar d t (.app b x y) e
    | cell i =>
      rw [fixed (d.closed i)] at e
      exact atCell d t (.app b x y) _ e
    | abs => exact (rigidApp (b t) _ _ e).elim
    | app l u w =>
      have c := cancel (b t) (l t) e
      exact (f t u c.1).app (g t w c.2)
  | abs x f =>
    cases j with
    | atom => exact atVar d t (.abs x) e
    | cell i =>
      rw [fixed (d.closed i)] at e
      exact atCell d t (.abs x) _ e
    | abs l => exact (f t.lift l ((wrap_iff 1 _ _).mp e)).abs
    | app b => exact (rigidApp (b t) _ _ e.symm).elim

theorem oneRow {a n p q} (d : Stream a) (u : Input (n+1) p) (w : Input (n+1) q) :
    Solves (wrap (n+1) p) (wrap (n+1) q) (a 0) ↔
    sub (taggedRow n (a 0) (d.closed 0) 0).val p ≈β
    sub (taggedRow n (a 0) (d.closed 0) 0).val q := by
  have good (i) (hi : i < n+1) : (∃ l, row n (a 0) i = v l) ∨
      ∃ l, row n (a 0) i = a l := by
    by_cases j : i < n
    · exact .inl ⟨i,tail j _⟩
    · rw [show i = n by omega,first (d.closed 0)]
      exact .inr ⟨0,rfl⟩
  rw [originalRow]
  constructor
  · intro e
    simpa only [subSub,taggedRow] using e.inst (labels 0)
  · intro e
    obtain ⟨x,f,r,_⟩ := simplify d u.2.2 u.1 good
    obtain ⟨y,g,l,_⟩ := simplify d w.2.2 w.1 good
    have h : sub (labels 0) x ≈β sub (labels 0) y := by
      apply (changeSides (f.inst _) (g.inst _)).mp
      rw [subSub,subSub]
      exact e
    exact f.trans ((reflect d (labelsTagged 0) r l h).trans g.symm)

end FrontierResearch.Hierarchy
