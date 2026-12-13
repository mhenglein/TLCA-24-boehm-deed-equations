import FrontierResearch.Control

/-! A singleton at the identity. The criterion is on the readings of
the probe, before any particular equation has been chosen. -/
namespace FrontierResearch.Probe
open T Rows Diagram Universal
local infixl:72 " ⬝ " => T.ap

def readings (s : T) (c : Env) : Env := fun i => s ⬝ c i

/-- The two rows have the same equality pattern on the specified syntax. -/
def Matches (good : T → Prop) (r d : Env) :=
  ∀ p q, good p → good q → (sub d p ≈β sub d q ↔ sub r p ≈β sub r q)

theorem answer {m c p q} (hc : Markers m c) (hp : Input m p) (hq : Input m q) (s) :
    Solves (normalized c p) (normalized c q) s ↔
      sub (readings s c) p ≈β sub (readings s c) q :=
  (codes hc hp hq s).symm.trans (encoded hp hq (a:=readings s c) (fun _ _ => .refl _))

/-- The diagonal fixes the true bit. One genuine failure fixes the false bit. -/
theorem singletonIff {n c good x s} (hc : Markers (n+1) c)
    (input : ∀ p, good p → Input (n+1) p)
    (fails : ∃ p q, good p ∧ good q ∧ ¬ Solves (wrap (n+1) p) (wrap (n+1) q) x) :
    Sufficient good (n+1) c x [s] ↔ Matches good (row n x) (readings s c) := by
  have change (p q) (u : good p) (w : good q) :=
    answer hc (input p u) (input q w) s
  constructor
  · intro h p q u w
    rw [← change p q u w,← originalRow]
    have yes (i j) (a : good i) (b : good j)
        (g : Solves (normalized c i) (normalized c j) s) :
        Solves (wrap (n+1) i) (wrap (n+1) j) x := by
      exact (h i i i j a a a b (by
        intro t ht
        obtain rfl := List.mem_singleton.mp ht
        exact iff_of_true (.refl _) g)).mp (.refl _)
    refine ⟨yes p q u w,fun g => Classical.byContradiction fun bad => ?_⟩
    obtain ⟨i,j,a,b,f⟩ := fails
    exact f ((h p q i j u w a b (by
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact iff_of_false bad (fun e => f (yes i j a b e)))).mp g)
  · intro h p q i j u w a b obs
    rw [originalRow,originalRow,← h p q u w,← h i j a b,← change p q u w,← change i j a b]
    exact obs s (by simp)

theorem wholeIff {n c s x} (hc : Markers (n+2) c) :
    Sufficient (CleanInput (n+2)) (n+2) c x [s] ↔
      Matches (CleanInput (n+2)) (row (n+1) x) (readings s c) := by
  obtain ⟨p,q,_,no⟩ := controls n x
  exact singletonIff hc (fun _ h => h.1) ⟨_,_,p,q,no⟩

theorem bodyIff {n c s x} (hc : Markers (n+2) c) :
    Sufficient (CleanBody (n+2)) (n+2) c x [s] ↔
      Matches (CleanBody (n+2)) (row (n+1) x) (readings s c) := by
  obtain ⟨p,q,_,no⟩ := controls n x
  exact singletonIff hc (fun _ h => h.1) ⟨_,_,p.body,q.body,no⟩

theorem wholeOfRoot {m p} (hp : CleanBody m p) (e : rootEta p = 0) :
    CleanInput m p := by
  refine ⟨hp.1,(countZero _).mp ?_⟩
  rw [countWrap e]
  exact (countZero _).mpr hp.2

theorem cleanApp {m p q} (hp : CleanBody m p) (hq : Scope m q)
    (nq : Normal q) (eq : EtaFree q) : CleanBody m (p ⬝ q) :=
  ⟨⟨⟨hp.1.1,hq⟩,by simp [Head],hp.1.2.1,hp.1.2.2,nq⟩,hp.2,eq⟩

def double (n : Nat) := v (n+1) ⬝ (v (n+1) ⬝ v 0)

theorem doubleAt (n) : sub (row (n+1) ident) (double n) ≈β v 0 := by
  have hi : Closed ident := by simp [Closed,ident]
  simp only [double,sub,first hi,tail (n:=n+1) (i:=0) (by omega)]
  exact (identity _).trans (identity _)

/-- Only the innermost prefix binder could introduce an eta redex.
Replace its final argument by a double application of the first slot. -/
theorem removeBoundary {n d}
    (h : Matches (CleanInput (n+2)) (row (n+1) ident) d) :
    Matches (CleanBody (n+2)) (row (n+1) ident) d := by
  let r := row (n+1) ident
  have hd : CleanInput (n+2) (double n) :=
    wholeOfRoot (by simp [double,CleanBody,Input,Neutral,Head]) rfl
  have hy := (controls n ident).1
  have orig : sub r (double n) ≈β sub r (v 0) := doubleAt n
  have obs := (h _ _ hd hy).mpr orig
  have replace (p) (hp : CleanBody (n+2) p) :
      ∃ u, CleanInput (n+2) u ∧ sub d u ≈β sub d p ∧ sub r u ≈β sub r p := by
    by_cases ends : ∃ f, p = f ⬝ v 0
    · obtain ⟨f,rfl⟩ := ends
      have hf : CleanBody (n+2) f := ⟨⟨hp.1.1.1,hp.1.2.2.1,hp.1.2.2.2.1⟩,hp.2.1⟩
      exact ⟨_,wholeOfRoot (cleanApp hf hd.1.1 hd.1.2.2 hd.body.2) rfl,
        (Conv.refl _).app obs,(Conv.refl _).app orig⟩
    · exact ⟨p,wholeOfRoot hp ((rootZero p).mpr (fun f e => ends ⟨_,e⟩)),.refl _,.refl _⟩
  intro p q hp hq
  obtain ⟨u,hu,a,b⟩ := replace p hp
  obtain ⟨w,hw,g,j⟩ := replace q hq
  exact (changeSides a g).symm.trans ((h u w hu hw).trans (changeSides b j))

theorem stripIff {n c s} (hc : Markers (n+2) c) :
    Sufficient (CleanInput (n+2)) (n+2) c ident [s] ↔
    Sufficient (CleanBody (n+2)) (n+2) c ident [s] :=
  ⟨fun h => (bodyIff hc).mpr (removeBoundary ((wholeIff hc).mp h)),restrict⟩
