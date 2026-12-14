import FrontierResearch.Hierarchy.PointHeight

/-! The finite-column criterion for probes required to keep the first
reading. Every candidate in the construction is recoverable when the
first reading can vary. -/
namespace FrontierResearch.Hierarchy.Columns
open T Candidate Commands Ground Layer Rows
open Hierarchy.Quotient (Exact InClass node read readerClosed hasClosed rigidTag)
local infixl:72 " ⬝ " => T.ap

abbrev Sizes := Nat → Nat → Nat
def Bounded (f : Sizes) := ∀ n, ∃ m, ∀ k, f n k ≤ m

def packet (n : Nat) (x : T) := wrap (n+1) (v 0 ⬝ over (n+1) x)

def closedTerm (i : Nat) := Program.run (Enumerate.enumerate i) ident

def Special (f : Sizes) (t : T) :=
  t = ident ∨ ∃ n i k, i < f n k ∧ t = packet n (closedTerm i)

variable {s : Alphabet} {f : Sizes} {n i : Nat} {x y : T}

theorem termClosed (i) : Closed (closedTerm i) :=
  substituted (fun _ => DeedProbe.safeI.1) _

theorem termCovers (h : Closed x) : ∃ i, closedTerm i = x := by
  obtain ⟨i,e⟩ := Enumerate.covers x
  exact ⟨i,by rw [closedTerm,e,Program.run,fixed h]⟩

theorem packetSub (σ n x) : sub σ (packet n x) = packet n (sub σ x) := by
  unfold packet
  rw [subWrap,sub,sub,show sub (under (n+1) σ) (over (n+1) x) = over (n+1) (sub σ x)
    from Program.subUnder (n+1) σ x]
  rfl

theorem packetInj (e : packet n x ≈β packet n y) : x ≈β y := by
  have h := (wrap_iff (n+1) _ _).mp e
  exact overReflect (cancel (rigidVar 0) (rigidVar 0) h).2

theorem packetScope (n) (h : Scope i x) : Scope i (packet n x) := by
  apply (scopeWrap ..).mpr
  refine ⟨by simp; omega,?_⟩
  have e := overScope (n+1) h
  rwa [show i+(n+1)=n+1+i by omega] at e

theorem packetNormal (n) (h : Normal x) : Normal (packet n x) := by
  have w {t} (i) (a : Normal t) : Normal (wrap i t) := by
    induction i with
    | zero => exact a
    | succ _ l => exact l
  exact w (n+1) ⟨by simp [Head],trivial,renNormal h _⟩

theorem packetOrder (n x) : Order (n+1) (packet n x) :=
  ⟨_,rigidApp (rigidVar 0) (over (n+1) x),.refl _⟩

theorem freePacket (n i) : ¬ Grounded (packet n (v i)) := by
  intro h
  have j := groundedFixed h (fun _ => ident)
  rw [packetSub] at j
  exact rigidVar i _ (packetInj j)

theorem specialClosed (a : Special f x) : Closed x := by
  rcases a with rfl|⟨n,i,_,_,rfl⟩
  · exact DeedProbe.safeI.1
  · exact packetScope _ (termClosed _)

theorem specialMember (s) (a : Special f x) : InClass (Special f) s x :=
  ⟨x,a,by rw [Program.run,fixed (specialClosed a)]; exact .refl _⟩

theorem thin (s) (h : Bounded f) : Thin (Special f) s := by
  intro d
  obtain ⟨m,g⟩ := h (d-1)
  let a : Env := push ident (fun i => packet (d-1) (closedTerm i))
  refine ⟨m+1,a,?_⟩
  intro x o j
  obtain ⟨t,l,u⟩ := j
  rw [Program.run,fixed (specialClosed l)] at u
  rcases l with rfl|⟨n,i,k,w,rfl⟩
  · exact ⟨0,Nat.zero_lt_succ _,u⟩
  · have z := sameOrder o (packetOrder ..) u
    have r : d-1 = n := by omega
    rw [← r] at w u
    have y := g k
    exact ⟨i+1,by omega,u⟩

def trial (n j : Nat) := v (n+1) ⬝ packet j (v 0)
def base (n : Nat) := v (n+1) ⬝ ident

theorem inputs (n j) : Input (n+2) (trial n j) ∧ Input (n+2) (base n) :=
  ⟨⟨⟨Nat.lt_succ_self _,packetScope j (Nat.zero_lt_succ _)⟩,by simp [trial,Head],
      by simp [Head],trivial,packetNormal j trivial⟩,
    by simp [base,Input,Neutral,Head,ident]⟩

theorem check {σ : Env} (g : σ (n+1) ≈β Quotient.reader s) (j) :
    sub σ (trial n j) ≈β sub σ (base n) ↔
      H s 0 (packet j (σ 0)) ≈β H s 0 ident := by
  simp only [trial,base,sub,packetSub,fixed DeedProbe.safeI.1]
  have l := (g.app (Conv.refl (packet j (σ 0)))).trans (read ..)
  have r := (g.app (Conv.refl ident)).trans (read ..)
  exact (changeSides l r).trans ⟨fun h => (cancel (rigidTag _) (rigidTag _) h).2,
    fun h => (Conv.refl _).app h⟩

theorem noFixed {c} (hc : Markers (n+2) c) (e : Exact (Special f) s)
    (j) (h : ∀ m, ∃ k, m < f j k) :
    ¬ Point (Retains (n+1) c (Quotient.reader s)) (n+2) c (Quotient.reader s) := by
  obtain ⟨a,b⟩ := inputs n j
  intro point
  have ans := point _ _ _ _ a a a b (fun z hz => by
    refine iff_of_true (.refl _) ((Universal.deedRow a b hc).mpr ?_)
    apply (check (σ:=fun i => z ⬝ c i) hz.2 j).mpr
    obtain ⟨i,w⟩ := termCovers (show Closed (z ⬝ c 0) from ⟨hz.1,hc.closed _ (Nat.zero_lt_succ _)⟩)
    obtain ⟨k,g⟩ := h i
    exact (e ..).mpr (.inr ⟨specialMember s (.inr ⟨j,i,k,g,by rw [w]⟩),
      specialMember s (.inl rfl)⟩))
  have l := Probe.originalRow.mp (ans.mp (.refl _))
  have v := (check (n:=n) (σ:=row (n+1) (Quotient.reader s))
    (literal (first (readerClosed s) _)) j).mp l
  rw [tail (Nat.zero_lt_succ _)] at v
  apply freePacket j 0
  rcases (e ..).mp v with g|⟨d,_⟩
  · exact ⟨ident,DeedProbe.safeI.1,g⟩
  · exact hasClosed d

theorem criterion {c} (hc : Markers (n+2) c) (e : Exact (Special f) s) :
    Point Closed (n+2) c (Quotient.reader s) ∧
    (Point (Retains (n+1) c (Quotient.reader s)) (n+2) c (Quotient.reader s) ↔ Bounded f) := by
  refine ⟨Ground.point hc (closedClass e),?_,fixedFirst hc e ∘ thin s⟩
  intro p j
  apply Classical.byContradiction
  intro h
  apply noFixed hc e j _ p
  intro m
  obtain ⟨k,r⟩ := Classical.not_forall.mp (fun a => h ⟨m,a⟩)
  exact ⟨k,Nat.lt_of_not_ge r⟩

end FrontierResearch.Hierarchy.Columns
