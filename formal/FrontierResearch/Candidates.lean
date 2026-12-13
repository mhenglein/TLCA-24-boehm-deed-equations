import FrontierResearch.Information
import FrontierResearch.Relation
import FrontierResearch.ProbeRelabel

/-! Recovering one original membership bit on unrestricted inputs.
The transformation graph depends on the arity alone. -/
namespace FrontierResearch.Candidate
open T Diagram Rows Probe Plotkin
local infixl:72 " ⬝ " => T.ap

def Point (D : T → Prop) (m : Nat) (c : Env) (x : T) :=
  ∀ p q u w, Input m p → Input m q → Input m u → Input m w →
    (∀ s, D s → (Solves (normalized c p) (normalized c q) s ↔
      Solves (normalized c u) (normalized c w) s)) →
    (Solves (wrap m p) (wrap m q) x ↔ Solves (wrap m u) (wrap m w) x)

theorem deeds {m c x} (hc : Markers m c) :
    Point Information.CleanDeed m c x ↔ Point Closed m c x :=
  ⟨fun h p q u w a b d e f =>
    h p q u w a b d e ((Information.sameViews hc hc a b d e Iff).mpr f),
   fun h p q u w a b d e f =>
    h p q u w a b d e ((Information.sameViews hc hc a b d e Iff).mp f)⟩

theorem unary {c x} (hc : Markers 1 c) (hx : Closed x) : Point Closed 1 c x := by
  obtain ⟨s,hs,e⟩ := Information.unary hc x hx
  intro p q u w a b d f h
  exact (e p q a b).trans ((h s hs.1.1).trans (e u w d f).symm)

abbrev Assignment (m : Nat) := {a : Env // ∀ i, i < m → Closed (a i)}

def Same (m : Nat) (p q u w : T) :=
  ∀ a : Assignment m, sub a.val p ≈β sub a.val q ↔ sub a.val u ≈β sub a.val w

theorem rows {m c p q u w} (hc : Markers m c) (a : Input m p) (b : Input m q)
    (d : Input m u) (e : Input m w) :
    (∀ s, Closed s → (Solves (normalized c p) (normalized c q) s ↔
      Solves (normalized c u) (normalized c w) s)) ↔ Same m p q u w := by
  constructor
  · intro h σ
    exact ⟨(relation hc a b d e).mp (fun s k => (h s k).mp) _ σ.property,
      (relation hc d e a b).mp (fun s k => (h s k).mpr) _ σ.property⟩
  · intro h s k
    exact ⟨(relation hc a b d e).mpr (fun t l => (h ⟨t,l⟩).mp) s k,
      (relation hc d e a b).mpr (fun t l => (h ⟨t,l⟩).mpr) s k⟩

abbrev Vector (m) := Assignment m → Nat
noncomputable def profile (m : Nat) (p : T) : Vector m := fun a => name (sub a.val p)

/-- On each closed row, transpose two names twice. Keep an edge
exactly when this moves one single-body profile to the next. -/
def Edge {m} (a b d e : Vector m) (p q : T) :=
  Input m p ∧ Input m q ∧ shift a b d e (profile m p) = profile m q

/-- Each partial action must lift to a map of terms respecting one round
of parallel reduction. No effectiveness of this map is required. -/
def Lifts (n : Nat) (x : T) :=
  ∀ a b d e : Vector (n+1), ∃ g : T → T, Stable g ∧
    ∀ p q, Edge a b d e p q → g (sub (row n x) p) ≈β sub (row n x) q

theorem criterion {n c x} (hc : Markers (n+1) c) :
    Point Closed (n+1) c x ↔ Lifts n x := by
  constructor
  · intro h a b d e
    let R (t z : T) := ∃ p q, Edge a b d e p q ∧ sub (row n x) p = t ∧ sub (row n x) q = z
    have lift : Extends R := by
      apply (extendsIff R).mpr
      rintro _ _ _ _ ⟨p,u,⟨j,k,pu⟩,rfl,rfl⟩ ⟨q,w,⟨l,f,qw⟩,rfl,rfl⟩ eq
      apply originalRow.mp
      refine (h p q u w j l k f ((rows hc j l k f).mpr ?_)).mp (originalRow.mpr eq)
      intro i
      rw [← names,← names]
      change profile _ p i = profile _ q i ↔ profile _ u i = profile _ w i
      rw [← pu,← qw]
      exact moveInj.symm
    obtain ⟨g,hg,run⟩ := lift
    exact ⟨g,hg,fun p q hp => run _ _ ⟨p,q,hp,rfl,rfl⟩⟩
  · intro h p q u w j l k f obs
    have transfer {p q u w} (jp : Input (n+1) p) (jq : Input (n+1) q)
        (ju : Input (n+1) u) (jw : Input (n+1) w) (z : Same (n+1) p q u w)
        (eq : sub (row n x) p ≈β sub (row n x) q) :
        sub (row n x) u ≈β sub (row n x) w := by
      let v := profile (n+1)
      have bits (i) : v p i = v q i ↔ v u i = v w i :=
        names.trans ((z i).trans names.symm)
      obtain ⟨g,hg,run⟩ := h (v p) (v q) (v u) (v w)
      exact (run p u ⟨jp,ju,funext fun i => (movePair (bits i)).1⟩).symm.trans
        ((hg.respects eq).trans (run q w ⟨jq,jw,funext fun i => (movePair (bits i)).2⟩))
    have bits := (rows hc j l k f).mp obs
    rw [originalRow,originalRow]
    exact ⟨transfer j l k f bits,transfer k f j l fun i => (bits i).symm⟩

/-- The arguments under the head may themselves diverge. -/
def HasHead (x : T) :=
  ∃ d i ys, i < d ∧ x ≈β wrap d (stack (v i) ys)

theorem headOfNormal {x} (hx : Closed x) (h : Normal x) : HasHead x := by
  obtain ⟨d,i,ys,hi,_,e⟩ := DeedProbe.shape hx h
  exact ⟨d,i,ys,by simpa using hi,by rw [e]; exact .refl _⟩

theorem finiteReset {ts : List T} (ok : ∀ t ∈ ts, HasHead t) :
    ∃ xs, (∀ u ∈ xs, Probe.Safe u) ∧ ∀ t ∈ ts, stack t xs ≈β ident := by
  have bound : ∀ t ∈ ts, ∃ b, ∀ k, b ≤ k → stack t (DeedProbe.args k) ≈β ident := by
    intro t ht
    obtain ⟨d,i,ys,hi,e⟩ := ok t ht
    exact ⟨max d ys.length,fun _ h => (stackCongr e _).trans
      (DeedProbe.atHead ys hi (by omega) (by omega))⟩
  obtain ⟨k,h⟩ := Diagram.common (F:=fun t k => stack t (DeedProbe.args k) ≈β ident) ts bound
  exact ⟨_,fun _ hu => DeedProbe.safeArgs hu,h k (Nat.le_refl k)⟩

def insert (n : Nat) (xs : List T) : Env :=
  fun i => if i = n then stack (v i) xs else v i

theorem inserted {m p xs} (n) (ok : ∀ u ∈ xs, Probe.Safe u) (hp : Input m p) :
    Input m (sub (insert n xs) p) := by
  have h (i) (hi : i < m) : Input m (insert n xs i) := by
    have v' : CleanBody m (v i) := by simp [CleanBody,Input,Neutral,Head,hi]
    unfold insert
    split
    · exact (cleanStack v' xs ok).1
    · exact v'.1
  have a := fun i hi => (h i hi).2
  exact ⟨scopeSub hp.1 fun i hi => (h i hi).1,subHead hp.2.1 hp.1 a,subNormal hp.2.2 hp.1 a⟩

theorem stackClosed {x xs} (h : Closed x) (a : ∀ u ∈ xs, Probe.Safe u) : Closed (stack x xs) := by
  induction xs generalizing x with
  | nil => exact h
  | cons y ys ih => exact ih (x:=x ⬝ y) ⟨h,(a y (by simp)).1⟩ (fun u hu => a u (by simp [hu]))

theorem insertRow {x xs n p} (h : Closed x) (a : ∀ u ∈ xs, Probe.Safe u) (b : Input (n+1) p) :
    sub (row n x) (sub (insert n xs) p) = sub (row n (stack x xs)) p := by
  rw [subSub]
  apply agree b.1
  intro i hi
  by_cases e : i = n
  · subst i
    have k : xs.map (sub (row n x)) = xs := by
      calc
        _ = xs.map id := List.map_congr_left fun _ hx => fixed (a _ hx).1 _
        _ = xs := List.map_id _
    simp [insert,stackMap,k,first h,first (stackClosed h a)]
  · have j : i < n := by omega
    simp [insert,e,tail j]

/-- One pair of equations, chosen before the markers, loses the
entire preimage of I under application to any fixed safe list. -/
theorem hide {xs} (ok : ∀ u ∈ xs, Probe.Safe u) (n : Nat) :
    ∃ p q r, Input (n+2) p ∧ Input (n+2) q ∧ Input (n+2) r ∧ Same (n+2) p q p r ∧
      ∀ x, Closed x →
        (Solves (wrap (n+2) p) (wrap (n+2) q) x ↔ stack x xs ≈β ident) ∧
        ¬ Solves (wrap (n+2) p) (wrap (n+2) r) x := by
  obtain ⟨_,_,_,hs,hn,hb,all⟩ := Programs.enumeration
  obtain ⟨h,hh,yes,no⟩ := Plotkin.witness hs hn hb all
  obtain ⟨a,b,d⟩ := inputs hh n
  refine ⟨_,_,_,inserted (n+1) ok a,inserted (n+1) ok b,inserted (n+1) ok d,?_,?_⟩
  · intro s
    simp only [subSub]
    apply agreeAt hh yes
    simpa [insert] using s.property n (by omega)
  · intro x hx
    have j := originals hh no n (stackClosed hx ok)
    simp only [originalRow] at j ⊢
    rw [insertRow hx ok a,insertRow hx ok b,insertRow hx ok d]
    exact j

theorem finiteLoss {ts : List T} (h : ∀ t ∈ ts, Closed t ∧ HasHead t) (n : Nat) :
    ∃ p q r, Input (n+2) p ∧ Input (n+2) q ∧ Input (n+2) r ∧ Same (n+2) p q p r ∧
      (∀ t ∈ ts, Solves (wrap (n+2) p) (wrap (n+2) q) t) ∧
      ∀ x, Closed x → ¬ Solves (wrap (n+2) p) (wrap (n+2) r) x := by
  obtain ⟨xs,ok,hit⟩ := finiteReset (ts:=ts) fun t ht => (h t ht).2
  obtain ⟨p,q,r,a,b,d,s,f⟩ := hide ok n
  exact ⟨p,q,r,a,b,d,s,fun t ht => (f t (h t ht).1).1.mpr (hit t ht),fun x hx => (f x hx).2⟩

theorem headLoss {n c x} (hc : Markers (n+2) c) (hx : Closed x) (h : HasHead x) :
    ¬ Point Closed (n+2) c x := by
  obtain ⟨p,q,r,a,b,d,s,e,f⟩ := finiteLoss (ts:=[x]) (by simpa using And.intro hx h) n
  intro g
  exact f x hx ((g p q p r a b a d ((rows hc a b a d).mpr s)).mp (e _ (by simp)))

end FrontierResearch.Candidate
