import FrontierResearch.Opening
/-!
Bounded rank counts descent into a lambda or into the argument of
an application. Following the head of an application is free.
-/
namespace FrontierResearch.Observe
open T Plotkin Trace
local infixl:72 " ⬝ " => T.ap

theorem boundsRen (r t) :
    rank (ren r t) = rank t ∧ depth (ren r t) = depth t ∧ lead (ren r t) = lead t := by
  induction t generalizing r with
  | v => exact ⟨rfl,rfl,rfl⟩
  | ap _ _ f a =>
    simp only [rank,depth,lead,ren,(f r).1,(f r).2.1,(a r).1,(a r).2.1,and_self]
  | lam _ h => simp [rank,depth,lead,h]

theorem bounded (t) : rank t ≤ depth t ∧ lead t ≤ depth t := by
  induction t <;> simp only [rank,depth,lead] <;> omega

def Layers (n k h b r : Nat) (p x : T) := Family n k (h+1) b p x ∧ lead p ≤ r

theorem openLayer {n k h b r p x} (a : Layers n k h b (r+1) p x)
    {j} (l : n ≤ j) (u : j < n+2) :
    Layers n k h (b+1) r (probe j p) (x ⬝ passive n k j) := by
  have e := a.1.2.2.2.2.applyProbe l u
  rcases a with ⟨⟨nf,ef,g,d,_⟩,z⟩
  by_cases hp : Head p
  · rw [probeHead hp] at e ⊢
    exact ⟨⟨⟨hp,nf,trivial⟩,⟨ef,trivial⟩,by simp only [rank]; omega,
      by simp only [depth]; omega,e⟩,Nat.zero_le _⟩
  obtain ⟨t,rfl⟩ := notHead hp
  simp only [rank,depth,lead] at g d z
  obtain ⟨q,w,v⟩ := boundsRen (unbind j) t
  exact ⟨⟨renNormal (t:=t) nf _,freeRen ef.1 _,by rw [probe,q]; omega,
    by rw [probe,w]; omega,e⟩,by rw [probe,v]; omega⟩

noncomputable def merge (n : Nat) (u w : T) : T := by
  classical
  exact if h : ∃ t, EtaFree t ∧ probe n t = u ∧ probe (n+1) t = w
    then Classical.choose h else ident

theorem mergeProbes {p} (e : EtaFree p) (n) :
    merge n (probe n p) (probe (n+1) p) = p := by
  have h : ∃ t, EtaFree t ∧ probe n t = probe n p ∧ probe (n+1) t = probe (n+1) p :=
    ⟨p,e,rfl,rfl⟩
  unfold merge
  rw [dif_pos h]
  obtain ⟨a,b,c⟩ := Classical.choose_spec h
  exact recoverProbes a e b c

theorem byLayers {n k h b r} (a : ∀ j, j ≤ b+r → Sorts (Family n k h j))
    (room : b+r ≤ k) : Sorts (Layers n k h b r) := by
  induction r generalizing b with
  | zero =>
    intro f hf
    obtain ⟨c,hc,e⟩ := neutralSort (n:=n) (h:=h) (b:=b) room (a b (by omega)) f hf
    refine ⟨c,hc,fun t x h => e t x ⟨h.1,?_⟩⟩
    rintro p rfl
    have v := h.2
    simp [lead] at v
  | succ r ih =>
    have d := ih (b:=b+1) (fun i hi => a i (by omega)) (by omega)
    apply combine d d (l:=passive n k n) (r:=passive n k (n+1))
      (passiveClosed (by omega) _) (passiveClosed (by omega) _) (merge n)
    intro t x h
    exact ⟨_,_,_,_,openLayer h (j:=n) (by omega) (by omega),
      openLayer h (j:=n+1) (by omega) (by omega),.refl _,.refl _,mergeProbes h.1.2.1 _⟩

def space : Nat → Nat → Nat
  | 0,b => b
  | h+1,b => space h (b+b)

theorem enough (h b) : b ≤ space h b := by
  induction h generalizing b with
  | zero => exact Nat.le_refl _
  | succ h ih => exact Nat.le_trans (by omega) (ih (b+b))

theorem monotone {a b} (e : a ≤ b) (h) : space h a ≤ space h b := by
  induction h generalizing a b with
  | zero => exact e
  | succ h ih => exact ih (a:=a+a) (b:=b+b) (by omega)

/-- One classifier, uniform in all presentations satisfying Seen. -/
theorem discriminate (n h b k) (e : space h b ≤ k) : Sorts (Family n k h b) := by
  induction h generalizing b with
  | zero => exact zeroSort n k b
  | succ h ih =>
    have room := Nat.le_trans (enough h (b+b)) e
    have layers := byLayers (n:=n) (h:=h) (b:=b) (r:=b)
      (fun j d => ih j (Nat.le_trans (monotone d h) e)) room
    intro f hf
    obtain ⟨c,hc,r⟩ := layers f hf
    exact ⟨c,hc,fun t x y => r _ _ ⟨y,Nat.le_trans (bounded _).2 y.2.2.2.1⟩⟩

/-- Uniqueness follows from classification. A presentation need not
have the same outer constructor as the syntax it presents. -/
theorem presentationUnique {n h b k t u x y} (room : space h b ≤ k)
    (a : Family n k h b t x) (d : Family n k h b u y) (e : x ≈β y) : t = u := by
  classical
  apply Classical.byContradiction
  intro ne
  obtain ⟨c,_,law⟩ := discriminate n h b k room
    (fun z => if z = t then konst else second)
    (by intro z; split <;> simp [Closed,konst,second])
  have l : c ⬝ x ≈β konst := by simpa using law _ _ a
  have r : c ⬝ y ≈β second := by simpa only [if_neg (Ne.symm ne)] using law _ _ d
  have bad := uniqueNF (p:=konst) (q:=second) trivial trivial
    (l.symm.trans (((Conv.refl c).app e).trans r))
  contradiction

end FrontierResearch.Observe
