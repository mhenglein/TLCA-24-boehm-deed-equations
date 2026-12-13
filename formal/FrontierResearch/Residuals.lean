import FrontierResearch.Candidates
import FrontierResearch.Fixed

/-! Divergence need not lose information. Two fixed assignments suffice
if all possible redexes in the residuals are inside closed islands. -/
namespace FrontierResearch.Candidate
open T Rows Probe Plotkin
local infixl:72 " ⬝ " => T.ap

def Hard (p : T) := ∀ {s k}, Tagged k s → Rigid (sub s p)

theorem hardVar (i) : Hard (v i) :=
  fun {_ _} h => rigidOfStill (h.inert i).1 (fun {_} => (h.inert i).2 _)

inductive Residual : T → Prop
  | atom (i) : Residual (v i)
  | const {p} : Closed p → Residual p
  | app {p q} : Hard p → Residual p → Residual q → Residual (p ⬝ q)
  | abs {p} : Residual p → Residual (lam p)

/-- Below binders the two tag rows leave the same variables alone. -/
structure Twin (s t : Env) : Prop extends Sharp.Pair s t where
  keep : ∀ i j, s i = v j → j = i

theorem Twin.under {s t} (h : Twin s t) : Twin (ext s) (ext t) := by
  refine ⟨h.toPair.lift,?_⟩
  intro i j e
  cases i with
  | zero => exact (v.inj e).symm
  | succ i =>
    rcases h.next i with ⟨l,eq⟩|⟨l,eq,_⟩
    · simp [ext,eq,h.keep i l eq] at e
      exact e.symm
    · simp [ext,eq,tag] at e

theorem twins : Twin (labels 0) (labels 1) :=
  ⟨⟨labelsTagged _,labelsTagged _,fun i => .inr
    ⟨i,by simp [labels],by simp [labels,Nat.add_comm]⟩⟩,by simp [labels,tag]⟩

theorem frozenVar {s k i n p} (h : Tagged k s) (e : Run n (s i) p) : p = s i := by
  induction n with
  | zero => cases e; rfl
  | succ _ ih =>
    cases e with
    | step a b => rw [(h.inert i).2 _ a] at b; exact ih b

/-- Lift matches to the open source, then synchronize them on that side. -/
theorem vsVar {s t p i} (h : Twin s t) (a : sub s p ≈β s i) (b : sub t p ≈β t i) :
    p ≈β v i := by
  have hit {r k} (g : Tagged k r) (e : sub r p ≈β r i) :
      ∃ n u, Run n p u ∧ sub r u = r i := by
    obtain ⟨_,_,_,j,l⟩ := e
    obtain ⟨_,r',f⟩ := liftRun g j
    exact ⟨_,_,r',f.trans (frozenVar g l)⟩
  obtain ⟨_,_,l,e⟩ := hit h.left a
  obtain ⟨_,_,r,f⟩ := hit h.right b
  obtain ⟨w,u,z⟩ := grid l r
  have eq : w = v i := Sharp.reflectPair h.toPair
    (frozenVar h.left (e ▸ u.inst s)) (frozenVar h.right (f ▸ z.inst t))
  exact eq ▸ (l.cat u).conv

theorem vsClosed {p s t} (h : Twin s t) (g : Residual p)
    (a : sub s p ≈β sub t p) : p ≈β sub s p := by
  induction g generalizing s t with
  | atom i =>
    rcases h.next i with ⟨j,e⟩|⟨k,e,f⟩
    · rw [sub,e,h.keep i j e]; exact .refl _
    · obtain ⟨_,_,_,r,l⟩ := a
      have eq : s i = t i := (frozenVar h.left r).symm.trans (frozenVar h.right l)
      rw [e,f] at eq
      have hh := congrArg lead (ap.inj eq).2
      simp [towerLead] at hh
  | const c => rw [fixed c]; exact .refl _
  | app k _ _ l r =>
    have e := cancel (k h.left) (k h.right) a
    exact (l h e.1).app (r h e.2)
  | abs _ ih => exact (ih h.under ((wrap_iff 1 _ _).mp a)).abs

theorem reflect {p q s t} (h : Twin s t) (a : Residual p) (b : Residual q)
    (e : sub s p ≈β sub s q) (f : sub t p ≈β sub t q) : p ≈β q := by
  induction a generalizing s t q with
  | atom => exact (vsVar h e.symm f.symm).symm
  | const c =>
    rw [fixed c] at e f
    exact e.trans (vsClosed h b (e.symm.trans f)).symm
  | @app p r k u v l j =>
    cases b with
    | atom => exact vsVar h e f
    | const c =>
      rw [fixed c] at e f
      exact (vsClosed h (.app k u v) (e.trans f.symm)).trans e
    | abs => exact (rigidApp (k h.left) _ _ e).elim
    | app y w z =>
      have g := cancel (k h.left) (y h.left) e
      have i := cancel (k h.right) (y h.right) f
      exact (l h w g.1 i.1).app (j h z g.2 i.2)
  | abs u ih =>
    cases b with
    | atom => exact vsVar h e f
    | const c =>
      rw [fixed c] at e f
      exact (vsClosed h (.abs u) (e.trans f.symm)).trans e
    | abs w => exact (ih h.under w ((wrap_iff 1 _ _).mp e) ((wrap_iff 1 _ _).mp f)).abs
    | app y => exact (rigidApp (y h.left) _ _ e.symm).elim

def Shell (x : T) := ∃ d r, Closed r ∧ (Rigid r ∨ Absorbs r) ∧ x = wrap d r

theorem Shell.closed {x} (h : Shell x) : Closed x := by
  obtain ⟨d,r,c,_,rfl⟩ := h
  exact (scopeWrap ..).mpr (bigger c _)

theorem simplify {m p} {a : Env} (j : Normal p) (k : Scope m p)
    (h : ∀ i, i < m → (∃ l, a i = v l) ∨ Shell (a i)) :
    ∃ u, sub a p ≈β u ∧ Residual u ∧ (Head p → Hard u ∨ Shell u) := by
  induction p generalizing a m with
  | v i =>
    refine ⟨a i,.refl _,?_⟩
    rcases h i k with ⟨l,e⟩ | c
    · rw [e]
      exact ⟨.atom _,fun _ => .inl (hardVar _)⟩
    · exact ⟨.const c.closed,fun _ => .inr c⟩
  | lam p ih =>
    have extH (i) (e : i < m+1) : (∃ l, ext a i = v l) ∨ Shell (ext a i) := by
      cases i with
      | zero => exact .inl ⟨0,rfl⟩
      | succ i =>
        rcases h i (by omega) with ⟨l,g⟩ | c
        · exact .inl ⟨l+1,by simp [ext,g]⟩
        · simpa only [ext,fixedRen c.closed] using Or.inr (a:=∃ l, a i = v l) c
    obtain ⟨u,e,f,_⟩ := ih j k extH
    exact ⟨_,e.abs,.abs f,fun hp => (hp _ rfl).elim⟩
  | ap p q ih it =>
    obtain ⟨u,e,f,b⟩ := ih j.2.1 k.1 h
    obtain ⟨z,l,g,_⟩ := it j.2.2 k.2 h
    have app := e.app l
    have hard (r : Hard u) : Hard (u ⬝ z) := fun {_ _} h => rigidApp (r h) _
    rcases b j.1 with r | ⟨d,t,c,w,rfl⟩
    · exact ⟨_,app,.app r f g,fun _ => .inl (hard r)⟩
    · cases d with
      | zero =>
        rcases w with w|w
        · have r : Hard (wrap 0 t) := by
            intro s _ _
            rwa [wrap,fixed c]
          exact ⟨_,app,.app r f g,fun _ => .inl (hard r)⟩
        · exact ⟨t,app.trans (w z),.const c,fun _ => .inr ⟨0,t,c,.inr w,rfl⟩⟩
      | succ d =>
        have shell : Shell (wrap d t) := ⟨d,t,c,w,rfl⟩
        refine ⟨_,app.trans ?_,.const shell.closed,fun _ => .inr shell⟩
        apply Conv.trans (Par.beta (idle _) (idle _)).conv
        rw [fixed shell.closed]
        exact .refl _

def taggedRow (n : Nat) (x : T) (hx : Closed x) (k : Nat) : Assignment (n+1) := by
  refine ⟨fun i => sub (labels k) (row n x i),?_⟩
  intro i hi
  change Closed (sub (labels k) (row n x i))
  by_cases j : i < n
  · rw [tail j,sub]; exact tagClosed _
  · have e : i = n := by omega
    rwa [e,first hx,fixed hx]

theorem twoRows {x n p q} (h : Shell x) (a : Input (n+1) p) (b : Input (n+1) q) :
    Solves (wrap (n+1) p) (wrap (n+1) q) x ↔
      ∀ k, k ≤ 1 → sub (taggedRow n x h.closed k).val p ≈β sub (taggedRow n x h.closed k).val q := by
  have good (i) (hi : i < n+1) : (∃ l, row n x i = v l) ∨ Shell (row n x i) := by
    by_cases j : i < n
    · exact .inl ⟨i,tail j _⟩
    · have e : i = n := by omega
      rw [e,first h.closed]
      exact .inr h
  rw [originalRow]
  constructor
  · intro e k _
    simpa only [subSub,taggedRow] using e.inst (labels k)
  · intro e
    obtain ⟨u,f,r,_⟩ := simplify a.2.2 a.1 good
    obtain ⟨v,g,l,_⟩ := simplify b.2.2 b.1 good
    have k (i) (hi : i ≤ 1) : sub (labels i) u ≈β sub (labels i) v := by
      apply (changeSides (f.inst _) (g.inst _)).mp
      rw [subSub,subSub]
      exact e i hi
    exact f.trans ((reflect twins r l (k 0 (by decide)) (k 1 (by decide))).trans g.symm)

theorem constantReturns {n c x} (hc : Markers (n+1) c) (h : Shell x) :
    Point Closed (n+1) c x := by
  intro p q u w a b d e obs
  rw [twoRows h a b,twoRows h d e]
  exact forall_congr' fun i => forall_congr' fun _ =>
    (rows hc a b d e).mp obs (taggedRow n x h.closed i)

end FrontierResearch.Candidate
