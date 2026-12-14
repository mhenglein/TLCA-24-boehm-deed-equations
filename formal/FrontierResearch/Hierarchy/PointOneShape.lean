import FrontierResearch.Hierarchy.PointOneName
import FrontierResearch.Opening

/-! Syntactic promises before and after abstraction. -/
namespace FrontierResearch.Hierarchy.OneName
open T Plotkin Rows Probe Trace
local infixl:72 " ⬝ " => T.ap

open Universal (Full Occurs etaCount countZero countWrap rootEta)

def Field (n i t) := Scope (n+1) t ∧ Normal t ∧ etaCount t = i
def Form (n i t) := Full (n+1) t ∧ etaCount t = i ∧ etaCount (wrap (n+1) t) = i

variable {n i j : Nat} {p q : T}

theorem Field.more (f : Field n i p) (h : Head p) (g : Field n j q) :
    Field n (i+j) (p ⬝ q) :=
  ⟨⟨f.1,g.1⟩,⟨h,f.2.1,g.2.1⟩,by rw [etaCount,f.2.2,g.2.2]⟩

theorem liftCount (g : etaCount p = 0) : etaCount (wk p) = 0 :=
  (countZero _).mpr (Observe.freeRen ((countZero _).mp g) _)

theorem Field.hide (f : Field n 0 p) (h : rootEta (wk p) = 0) :
    Field n 0 (ignore p) :=
  ⟨scopeRen f.1 (fun _ e => Nat.succ_lt_succ e),renNormal f.2.1 _,
   by rw [ignore,etaCount,liftCount f.2.2,h]⟩

theorem Field.expand (f : Field n 0 p) (h : Head p) : Field n 1 (eta p) := by
  refine ⟨⟨scopeRen f.1 (fun _ e => Nat.succ_lt_succ e),Nat.zero_lt_succ _⟩,
    ⟨renHead h _,renNormal f.2.1 _,trivial⟩,?_⟩
  change etaCount (wk p ⬝ v 0) + (if wk (sub (one ident) (wk p)) = wk p then 1 else 0) = 1
  rw [dropWk,if_pos rfl,etaCount,liftCount f.2.2]
  rfl

theorem fullSpine (n) : Field n 0 (Universal.spine n) := by
  have aux {j t} (a : Scope (n+1) t) (b : j ≤ n) : Scope (n+1) (feed j t v) := by
    induction j generalizing t with
    | zero => exact a
    | succ j ih => exact ih ⟨a,by change j < n+1; omega⟩ (by omega)
  exact ⟨aux (Nat.lt_succ_self _) (Nat.le_refl n),(Universal.spineInput n).2.2,
    Universal.countSpine n⟩

theorem atVar (n) : Field n 0 (v n) := ⟨Nat.lt_succ_self _,trivial,rfl⟩
theorem atId (n) : Field n 0 ident := ⟨bigger DeedProbe.safeI.1 _,trivial,rfl⟩

theorem atSeat (n) : Field n 0 (slot n) := by
  have e : Field n 0 delta := ⟨by simp [delta],by simp [delta,Head],rfl⟩
  have a := (atVar n).more (by simp [Head]) (e.hide rfl)
  have b := a.more (by simp [Head]) e
  exact (atVar n).more (by simp [Head]) (b.more (by simp [Head]) (fullSpine n))

theorem atKey (n) : Field n 0 (key (v n) (slot n)) :=
  (atVar n).more (by simp [Head]) (((atSeat n).hide rfl).hide rfl)

theorem Field.accepted (f : Field n 0 p) (g : Field n 0 q) (h : Head p) (e : Head q) :
    Field n 0 (accept p q) := by
  refine ⟨⟨scopeRen f.1 (fun _ t => Nat.succ_lt_succ t),
    scopeRen g.1 (fun _ t => Nat.succ_lt_succ t),Nat.zero_lt_succ _⟩,
    ⟨renHead h _,renNormal f.2.1 _,renHead e _,renNormal g.2.1 _,trivial⟩,?_⟩
  simp only [accept,etaCount,liftCount f.2.2,liftCount g.2.2]
  rfl

theorem atQuery {h} (c : Closed h) (n) : Field n 0 (query (v n) (slot n) h) := by
  obtain ⟨a,b,e⟩ := DeedProbe.delaySafe c
  have f : Field n 0 (DeedProbe.delay h) := ⟨bigger a _,b,(countZero _).mpr e⟩
  have i := (atVar n).more (by simp [Head]) (atId n)
  have g := ((atVar n).more (by simp [Head]) (f.hide rfl)).more (by simp [Head]) (atId n)
  have j := (g.more (by simp [Head]) i).more (by simp [Head]) (atSeat n)
  exact (atVar n).more (by simp [Head])
    (((atSeat n).accepted j (by simp [Head,slot,seat]) (by simp [Head])).hide rfl)

theorem atHead (n) : Head (slot n) := by simp [Head,slot,seat]

theorem start (n) : Full (n+1) (slot n) :=
  ⟨⟨(atSeat n).1,atHead n,(atSeat n).2.1⟩,fun _ l =>
    .inr (.inr (Universal.spineUses (Nat.le_of_lt_succ l)))⟩

theorem finish (a : Full (n+1) p) (b : etaCount p = 0) (f : Field n 0 q)
    (g : Head q) {x} (e : Field n i x) : Form n i (p ⬝ (q ⬝ x)) := by
  have t := (show Field n 0 p from ⟨a.1.1,a.1.2.2,b⟩).more a.1.2.1 (f.more g e)
  simp only [Nat.zero_add] at t
  exact ⟨⟨⟨t.1,by simp [Head],t.2.1⟩,fun k l => .inl (a.2 k l)⟩,t.2.2,
    (countWrap (by rfl) _).trans t.2.2⟩

theorem promises {h} (c : Closed h) (n) :
    Form n 0 (prem n) ∧ Form n 0 (clean n) ∧ Form n 1 (expanded n) ∧
    Form n 0 (source n h) ∧ Form n 1 (target n h) ∧ Form n 0 (first n h) ∧
    Form n 0 (secondSide n h) ∧ Form n 1 (third n h) := by
  have k := atKey n
  have g := atQuery c n
  have kh : Head (key (v n) (slot n)) := by simp [key,Head]
  have gh : Head (query (v n) (slot n) h) := by simp [query,Head]
  have a := atSeat n
  have e := a.expand (atHead _)
  have f := finish (start n) a.2.2 k kh a
  have l := finish (start n) a.2.2 k kh (atId n)
  exact ⟨f,l,finish (start n) a.2.2 k kh e,finish (start n) a.2.2 g gh a,
    finish (start n) a.2.2 g gh e,finish f.1 f.2.1 g gh a,finish l.1 l.2.1 g gh a,
    finish l.1 l.2.1 g gh e⟩

end FrontierResearch.Hierarchy.OneName
