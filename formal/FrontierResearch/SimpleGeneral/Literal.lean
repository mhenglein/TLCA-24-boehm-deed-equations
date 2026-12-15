import FrontierResearch.SimpleGeneral.Trial

/-! Literal reflection in the auxiliary test. No node, marked atom or
tester occurrence can counterfeit a normal packet. -/
namespace FrontierResearch.SimpleGeneral
open T Trace Rows Plotkin Hierarchy
local infixl:72 " ⬝ " => T.ap

open Hierarchy.Quotient (rigidTag)
open Hierarchy.Layer

variable {d : Reader} {i j k n : Nat} {p q t : T}

/-- A plain term cannot have the distinguished u as its operator. -/
theorem Plain.noUse (a : Plain k p) (b : k+1 < n) (l : 1 < j)
    (e : sub (trial d k j) p ≈β trial d k i n ⬝ t) : False := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2+k := ⟨n-2-k,by omega⟩
  have g : ¬ trial d k i (m+2+k) ≈β loop := by
    rw [trial,plugOuter]; exact noLoopName _
  obtain ⟨_,_,_,h,_,y,_⟩ := a.app (trialName d i (Nat.ne_of_gt b)) g e
  have f := (h.name l y).2
  omega

/-- The target can use a different data tag. This lets one argument
cover both orientations of a merger crossing. -/
theorem Mark.literal (m : Mark d n p q) (b : k+1 < n) (a : Plain k t) (l : 1 < j)
    (e : sub (trial d k i) p ≈β sub (trial d k j) t) : p = t ∧ q = t := by
  induction m generalizing k t with
  | name =>
    have h := (a.name l e.symm).1
    exact ⟨h.symm,h.symm⟩
  | signal | use => exact (a.noUse b l e.symm).elim
  | abs _ ih =>
    obtain ⟨_,rfl,g,f⟩ := a.abs e.symm
    obtain ⟨rfl,rfl⟩ := ih (Nat.succ_lt_succ b) g f.symm
    exact ⟨rfl,rfl⟩
  | @app _ f _ _ _ h r _ left right =>
    by_cases z : f = v (k+1)
    · rw [z,sub,sub,trialOp] at e
      exact (a.noNode l (e.symm.trans (testAt ..))).elim
    · obtain ⟨_,_,rfl,u,v,g,y⟩ := a.app (h.trialRigid b r z i) (h.trialNoLoop b i) e.symm
      obtain ⟨rfl,rfl⟩ := left b u g.symm
      obtain ⟨rfl,rfl⟩ := right b v y.symm
      exact ⟨rfl,rfl⟩
  | node =>
    rw [subCall] at e
    obtain ⟨_,g⟩ := d.tagAt _ _ _ _
    exact (a.noNode (Nat.lt_trans (by decide : 0 < 1) l) (e.symm.trans g)).elim

theorem Reader.plainPacket (d : Reader) (k) : Plain k (pack d.h (v k)) := by
  have h : Scope (k+1+1) d.h := bigger d.ch _
  simp [Plain,pack,pair,payload,wk,fixedRen d.ch,d.nh,h,Head]

theorem Mark.packet (m : Mark d n p q) (b : k+1 < n) (l : 1 < j)
    (e : sub (trial d k i) p ≈β pack d.h (tag j)) :
    p = pack d.h (v k) ∧ q = pack d.h (v k) := by
  apply m.literal b (d.plainPacket k) l (i:=i)
  rw [subPack,sub,trialData,fixed d.ch]
  exact e

theorem Mark.literalI (m : Mark d n p q) (b : k+1 < n)
    (e : sub (trial d k i) p ≈β ident) : p = ident ∧ q = ident := by
  apply m.literal b (by simp [Plain,ident]) (by decide : 1 < 2) (i:=i)
  rw [fixed DeedProbe.safeI.1]
  exact e

theorem Mark.literalL (m : Mark d n p q) (b : k+1 < n)
    (e : sub (trial d k i) p ≈β lam ident) : p = lam ident ∧ q = lam ident := by
  apply m.literal b (by simp [Plain,ident]) (by decide : 1 < 2) (i:=i)
  rw [fixed (show Closed (lam ident) by simp [Closed,ident])]
  exact e

end FrontierResearch.SimpleGeneral
