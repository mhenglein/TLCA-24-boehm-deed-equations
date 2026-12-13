import FrontierResearch.Collapse

namespace FrontierResearch.Diagram
open T Machine Observe
local infixl:72 " ⬝ " => T.ap

theorem common {F : T → Nat → Prop} (ts : List T)
    (a : ∀ t ∈ ts, ∃ b, ∀ n, b ≤ n → F t n) :
    ∃ b, ∀ n, b ≤ n → ∀ t ∈ ts, F t n := by
  induction ts with
  | nil => exact ⟨0,by simp⟩
  | cons t ts ih =>
    obtain ⟨b,r⟩ := a t (by simp)
    obtain ⟨c,s⟩ := ih (fun x hx => a x (by simp [hx]))
    refine ⟨max b c,?_⟩
    intro n hn u hu
    rcases List.mem_cons.mp hu with eq|tail
    · subst u; exact r n (by omega)
    · exact s n (by omega) u tail

/-- A single closed assignment preserves and reflects all the indicated
equalities, even for an open, non-normalizing initial assignment. -/
theorem finite {m} (ts : List T) (good : ∀ t ∈ ts, Input m t ∧ EtaFree t) (a : Env) :
    ∃ s : Env, (∀ i, i < m → Closed (s i)) ∧
      ∀ p ∈ ts, ∀ q ∈ ts, (sub s p ≈β sub s q ↔ sub a p ≈β sub a q) := by
  obtain ⟨b,r⟩ := common (F:=fun t n => name (sub a t) < n ∧
      ∀ s, Implements n transition s → sub (assign s a) t ≈β s (name (sub a t)))
    ts (fun t u => collapse (good t u).1.2 (good t u).2 a)
  obtain ⟨d,h⟩ := finiteBound m (fun i => name (a i))
  let n := b+d+1
  obtain ⟨s,cl,inj,l⟩ := realize n transition
  have all := r n (by unfold n; omega)
  refine ⟨assign s a,fun i hi => cl _ (Nat.lt_of_le_of_lt (h i hi)
    (show d < n by unfold n; omega)),?_⟩
  intro p hp q hq
  rw [changeSides ((all p hp).2 s l) ((all q hq).2 s l),← names (x:=sub a p) (y:=sub a q)]
  exact ⟨inj _ _ (all p hp).1 (all q hq).1,fun j => by rw [j]; exact .refl _⟩

/-- The resulting closed probe may change the first entry. -/
theorem oneProbe {m c} (hc : Markers m c) (ts : List T)
    (good : ∀ t ∈ ts, Input m t ∧ EtaFree t) (a : Env) :
    ∃ s, Closed s ∧ ∀ p ∈ ts, ∀ q ∈ ts,
      (Rows.Enc m c p q s ↔ sub a p ≈β sub a q) := by
  obtain ⟨e,ce,equiv⟩ := finite ts good a
  obtain ⟨d,cd,l⟩ := decoder hc
  refine ⟨_,viaScope cd (tableScope ce),?_⟩
  intro p hp q hq
  exact (Rows.encoded (good p hp).1 (good q hq).1 (viaReads l e)).trans (equiv p hp q hq)

theorem bodies {n p} (h : EtaFree (wrap n p)) : EtaFree p := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

/-- Strip the entire prefix before testing eta-freedom. -/
def CleanBody (m : Nat) (p : T) := Input m p ∧ EtaFree p

def CleanInput (m : Nat) (p : T) := Input m p ∧ EtaFree (wrap m p)

theorem CleanInput.body {m p} (h : CleanInput m p) : CleanBody m p :=
  ⟨h.1,bodies h.2⟩

theorem prefixOnly : CleanBody 2 (ap (v 1) (v 0)) ∧ ¬ CleanInput 2 (ap (v 1) (v 0)) := by
  refine ⟨by simp [CleanBody,Input,Neutral,Head],fun h => h.2.1.2 (v 0) rfl⟩

/-- All pairwise original answers at x are reproduced simultaneously
by a closed probe depending on this finite family and x. -/
theorem profile {n c} (hc : Markers (n+1) c) (ts : List T)
    (good : ∀ t ∈ ts, CleanBody (n+1) t) (x : T) :
    ∃ s, Closed s ∧ ∀ p ∈ ts, ∀ q ∈ ts,
      (Rows.Enc (n+1) c p q s ↔ Solves (wrap (n+1) p) (wrap (n+1) q) x) := by
  obtain ⟨s,cs,e⟩ := oneProbe hc ts good (row n x)
  refine ⟨s,cs,?_⟩
  intro p hp q hq
  exact (e p hp q hq).trans ((changeSides (residual ..) (residual ..)).trans (wrap_iff ..)).symm

theorem four {n c p q u w} (hc : Markers (n+1) c)
    (hp : CleanBody (n+1) p) (hq : CleanBody (n+1) q)
    (hu : CleanBody (n+1) u) (hw : CleanBody (n+1) w) (x : T) :
    ∃ s, Closed s ∧
      (Rows.Enc (n+1) c p q s ↔ Solves (wrap (n+1) p) (wrap (n+1) q) x) ∧
      (Rows.Enc (n+1) c u w s ↔ Solves (wrap (n+1) u) (wrap (n+1) w) x) := by
  have all : ∀ t ∈ [p,q,u,w], CleanBody (n+1) t := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl|rfl) <;> assumption
  obtain ⟨s,cs,r⟩ := profile hc _ all x
  exact ⟨s,cs,r p (by simp) q (by simp),r u (by simp) w (by simp)⟩

/-- Issue 16 in the same raw-code convention as Rows.Determines. -/
theorem recovery {n c p q u w} (hc : Markers (n+1) c)
    (hp : CleanInput (n+1) p) (hq : CleanInput (n+1) q)
    (hu : CleanInput (n+1) u) (hw : CleanInput (n+1) w)
    (h : ∀ s, Closed s → (Rows.Enc (n+1) c p q s ↔ Rows.Enc (n+1) c u w s))
    (x : T) : Solves (wrap (n+1) p) (wrap (n+1) q) x ↔
      Solves (wrap (n+1) u) (wrap (n+1) w) x := by
  obtain ⟨s,cs,l,r⟩ := four hc hp.body hq.body hu.body hw.body x
  exact l.symm.trans ((h s cs).trans r)

/-- The binary instance, with arbitrary shared admissible markers. -/
theorem binary {c p q u w} (hc : Markers 2 c)
    (hp : CleanInput 2 p) (hq : CleanInput 2 q)
    (hu : CleanInput 2 u) (hw : CleanInput 2 w)
    (h : ∀ s, Closed s → (Rows.Enc 2 c p q s ↔ Rows.Enc 2 c u w s)) :
    ∀ x, Closed x → (Solves (wrap 2 p) (wrap 2 q) x ↔ Solves (wrap 2 u) (wrap 2 w) x) :=
  fun x _ => recovery hc hp hq hu hw h x

theorem codes {m c p q} (hc : Markers m c) (hp : Input m p) (hq : Input m q) (s) :
    Rows.Enc m c p q s ↔ Solves (normalized c p) (normalized c q) s :=
  changeSides ((normalize hp hc).1.app (.refl s)) ((normalize hq hc).1.app (.refl s))

/-- Even inclusion of the closed normalized solution sets suffices
for inclusion of the originals, for every candidate x. -/
theorem bodyInclusion {n c p q u w} (hc : Markers (n+1) c)
    (hp : CleanBody (n+1) p) (hq : CleanBody (n+1) q)
    (hu : CleanBody (n+1) u) (hw : CleanBody (n+1) w)
    (h : ∀ s, Closed s → Solves (normalized c p) (normalized c q) s →
      Solves (normalized c u) (normalized c w) s)
    (x : T) (e : Solves (wrap (n+1) p) (wrap (n+1) q) x) :
    Solves (wrap (n+1) u) (wrap (n+1) w) x := by
  obtain ⟨s,cs,l,r⟩ := four hc hp hq hu hw x
  exact r.mp ((codes hc hu.1 hw.1 _).mpr (h s cs ((codes hc hp.1 hq.1 _).mp (l.mpr e))))

theorem inclusion {n c p q u w} (hc : Markers (n+1) c)
    (hp : CleanInput (n+1) p) (hq : CleanInput (n+1) q)
    (hu : CleanInput (n+1) u) (hw : CleanInput (n+1) w)
    (h : ∀ s, Closed s → Solves (normalized c p) (normalized c q) s →
      Solves (normalized c u) (normalized c w) s)
    (x : T) (e : Solves (wrap (n+1) p) (wrap (n+1) q) x) :
    Solves (wrap (n+1) u) (wrap (n+1) w) x :=
  bodyInclusion hc hp.body hq.body hu.body hw.body h x e

theorem normalizedRecovery {n c p q u w} (hc : Markers (n+1) c)
    (hp : CleanInput (n+1) p) (hq : CleanInput (n+1) q)
    (hu : CleanInput (n+1) u) (hw : CleanInput (n+1) w)
    (h : ∀ s, Closed s → (Solves (normalized c p) (normalized c q) s ↔
      Solves (normalized c u) (normalized c w) s)) (x : T) :
    Solves (wrap (n+1) p) (wrap (n+1) q) x ↔
      Solves (wrap (n+1) u) (wrap (n+1) w) x :=
  ⟨inclusion hc hp hq hu hw (fun s z => (h s z).mp) x,
    inclusion hc hu hw hp hq (fun s z => (h s z).mpr) x⟩

end FrontierResearch.Diagram
