import FrontierResearch.Singleton
import FrontierResearch.Basis

/-! One operator for each number of free variables. Its argument is
the abstraction of a term, not a syntax code. -/
namespace FrontierResearch.Embedding
open T Commands Basis Trace Observe Diagram Universal
local infixl:72 " ⬝ " => T.ap

theorem kept {i j t} {σ : Env} (h : Occurs i t) (e : σ i = v j) :
    Occurs j (sub σ t) := by
  induction t generalizing i j σ with
  | v k => obtain rfl : i = k := h; rw [sub,e]; rfl
  | ap _ _ f a => exact Or.imp (fun z => f z e) (fun z => a z e) h
  | lam _ ih => exact ih (σ:=ext σ) (i:=i+1) (j:=j+1) h (by rw [ext,e,ren])

/-- A fresh last argument cannot come from a weakened replacement. -/
theorem etaSub {p} {σ : Env} (h : EtaFree p) (a : ∀ i, EtaFree (σ i)) :
    EtaFree (sub σ p) := by
  induction p generalizing σ with
  | v => exact a _
  | ap _ _ f x => exact ⟨f h.1 a,x h.2 a⟩
  | lam p ih =>
    rw [sub,etaAbs]
    refine ⟨ih h.1 (by rintro (_|i); trivial; exact freeRen (a i) _),?_⟩
    intro g e
    have fresh (i) : ¬ Occurs 0 (ext σ (i+1)) := absent.mpr ⟨_,rfl⟩
    cases p with
    | lam => contradiction
    | v i =>
      cases i with
      | zero => contradiction
      | succ i =>
        rw [sub] at e
        exact (fresh i (e.symm ▸ (show Occurs 0 (g ⬝ v 0) from Or.inr rfl))).elim
    | ap f t =>
      obtain ⟨rfl',u⟩ := ap.inj e
      subst g
      have z : t = v 0 := by
        cases t with
        | v i =>
          cases i with
          | zero => rfl
          | succ i =>
            rw [sub] at u
            exact (fresh i (u.symm ▸ (show Occurs 0 (v 0) from rfl))).elim
        | ap | lam => contradiction
      subst t
      exact kept (σ:=ext σ) (((etaAbs _).mp h).2 f rfl) rfl

def generators := push ident (push konst (push combS v))
def row (n : Nat) := padRow (n+3) generators

theorem bounded (n i) : Scope n (row n i) := by
  unfold row padRow
  split
  · rcases i with _|_|_|i <;> simp [generators,push,ident,konst,combS] <;> omega
  · simp [ident]

theorem express {n t} (h : Scope n t) :
    ∃ p, Neutral p ∧ EtaFree p ∧ sub (row n) p ≈β t := by
  obtain ⟨u,b,e⟩ := complete h
  suffices ∃ p, Neutral p ∧ EtaFree p ∧ sub (row n) p = u by
    obtain ⟨p,w,k,rfl⟩ := this
    exact ⟨p,w,k,e⟩
  clear e h t
  induction b with
  | var hi =>
    rename_i i m
    exact ⟨v (i+3),by simp [Neutral,Head],trivial,by
      rw [sub,row,padRow,if_pos (by omega)]; rfl⟩
  | I => exact ⟨v 0,by simp [Neutral,Head],trivial,rfl⟩
  | K => exact ⟨v 1,by simp [Neutral,Head],trivial,rfl⟩
  | S => exact ⟨v 2,by simp [Neutral,Head],trivial,rfl⟩
  | app _ _ f a =>
    obtain ⟨p,u,h,rfl⟩ := f
    obtain ⟨q,w,k,rfl⟩ := a
    exact ⟨p ⬝ q,⟨by simp [Head],u.1,u.2,w.2⟩,⟨h,k⟩,rfl⟩

def operator (s : Alphabet) := lam (state s (v 0))

theorem shut (s) : Closed (operator s) := by
  have a : Scope 1 (state s (v 0)) := by
    have cl {p} (e : Closed p) : Scope 1 p := widen e (by decide)
    have ask1 {i c x z} (hc : c < 4) (u : Scope 1 x) (w : Scope 1 z) :
        Scope 1 (ask s c i x z) :=
      ⟨⟨⟨⟨⟨cl (closedStart _),cl (selectorClosed hc)⟩,cl (s.shut i)⟩,u⟩,w⟩,by simp [ident]⟩
    have e : Scope 1 ident := by simp [ident]
    exact ask1 (by decide) (ask1 (by decide)
      ⟨cl (tagClosed _),Nat.zero_lt_succ _⟩ (ask1 (by decide) e e)) e
  exact a

theorem run (s p) : operator s ⬝ p ≈β state s p := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [state,subW,subH]
  exact .refl _

def image (u : T) (n : Nat) (t : T) := u ⬝ wrap n t

theorem action {s n l} (r : Works s n (row n) l) {τ : Env} (ht : ∀ i, Scope n (τ i))
    {p} (h : Neutral p) (e : EtaFree p) :
    sub (fun i => image (operator s) n (τ i)) p ≈β image (operator s) n (sub τ p) := by
  let code := fun i => Classical.choose (express (ht i))
  have spec (i) := Classical.choose_spec (express (ht i))
  have good (i) : Neutral (code i) := (spec i).1
  have clean (i) : EtaFree (code i) := (spec i).2.1
  have eq (i) : sub (row n) (code i) ≈β τ i := (spec i).2.2
  obtain ⟨m,g⟩ := finiteScope p
  have k : Neutral (sub code p) :=
    ⟨subHead h.1 g (fun i _ => good i),subNormal h.2 g (fun i _ => good i)⟩
  have j := replay r (bounded n) k (etaSub e clean)
  rw [subSub,subSub] at j
  refine (subCongr g ?_).trans (j.trans ((stateCongr s
    ((wrap_iff ..).mpr (subCongr g (fun i _ => eq i)))).trans (run ..).symm))
  intro i _
  exact (run ..).trans (((replay r (bounded n) (good i) (clean i)).trans
    (stateCongr s ((wrap_iff ..).mpr (eq i)))).symm)

/-- At each scope one closed term embeds all values simultaneously,
preserving every clean neutral operation, including binary application. -/
theorem embedding (n : Nat) : ∃ u, Closed u ∧
    (∀ p q, Scope n p → Scope n q → (image u n p ≈β image u n q ↔ p ≈β q)) ∧
    ∀ τ : Env, (∀ i, Scope n (τ i)) → ∀ p, Neutral p → EtaFree p →
      sub (fun i => image u n (τ i)) p ≈β image u n (sub τ p) := by
  obtain ⟨s,r⟩ := Program.implemented (n+3) generators n (bounded n)
  refine ⟨operator s,shut s,?_,fun _ ht _ h e => action r ht h e⟩
  intro p q hp hq
  refine ⟨fun h => ?_,fun h => (Conv.refl _).app ((wrap_iff ..).mpr h)⟩
  have k := (run s _).symm.trans (h.trans (run s _))
  have eq := Commands.reflect (c:=context s n (row n) Program.listing) r (valid (bounded n))
    ((scopeWrap n 0 p).mpr hp) ((scopeWrap n 0 q).mpr hq) k
  exact (reopen hp).symm.trans (eq.trans (reopen hq))

end FrontierResearch.Embedding
