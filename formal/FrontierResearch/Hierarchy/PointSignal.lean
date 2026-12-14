import FrontierResearch.Hierarchy.PointPeriodic
import FrontierResearch.Hierarchy.PointSlot

/-! A switch whose first argument can itself be the result of a
saturated call. The observed property is a one-step return. -/
namespace FrontierResearch.Hierarchy.Rotation
open T Rows Plotkin Trace Merge
local infixl:72 " ⬝ " => T.ap

def trigger (x t) := whenEqual x (tag 0 ⬝ x) ident (lam ident) t
def payload (x t) := Programs.put x (trigger x t)
def node (x t) := sealedPair (payload x t) (payload x ident)
def partialCall (x) := lam (node (wk x) (v 0))
def reader := lam (partialCall (v 0))

def Law (a : T) := ∀ x, a ⬝ (a ⬝ x ⬝ ident) ⬝ ident ≈β a ⬝ (a ⬝ x ⬝ ident) ⬝ lam ident

variable {x y p q t u a : T}

theorem subPayload (σ x t) : sub σ (payload x t) = payload (sub σ x) (sub σ t) := by
  simp only [payload,Programs.subPut,trigger,subWhenEqual,sub,fixed (tagClosed _)]
  rfl

theorem subNode (σ x t) : sub σ (node x t) = node (sub σ x) (sub σ t) := by
  rw [node,subSealed,subPayload,subPayload]
  rfl

theorem subPartial (σ x) : sub σ (partialCall x) = partialCall (sub σ x) := by
  rw [partialCall,sub,subNode,throughWk]
  rfl

theorem readerClosed : Closed reader := by
  have t := Commands.substituted (n:=0) (σ:=fun _ => ident)
    (by intro i; exact Nat.zero_lt_succ _) reader
  rw [reader,sub,subPartial] at t
  exact t

theorem once (x) : reader ⬝ x ≈β partialCall x := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subPartial]
  exact .refl _

theorem twice (x t) : partialCall x ⬝ t ≈β node x t := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subNode,dropWk]
  exact .refl _

theorem compute (x t) : reader ⬝ x ⬝ t ≈β node x t :=
  ((once x).app (.refl _)).trans (twice ..)

theorem nodeCongr (h : x ≈β y) (k : t ≈β u) : node x t ≈β node y u :=
  (compute ..).symm.trans ((((Conv.refl _).app h).app k).trans (compute ..))

theorem exposeNode (x t) : node x t ≈β tag 0 ⬝ sealedPair (payload x ident) (payload x t) :=
  turn ..

theorem firstField (h : node x t ≈β node y u) : x ≈β y :=
  (putFields ((sealedIff ..).mp h).1).1

theorem response (x t u) :
    node x t ≈β node x u ↔ t ≈β u ∨ Returns x ∧ Across ident (lam ident) t u := by
  rw [node,node,sealedIff]
  change _ ↔ _ ∨ (x ≈β tag 0 ⬝ x) ∧ _
  rw [← condition]
  exact ⟨fun h => (putFields h.1).2,fun h => ⟨Programs.putCongr (.refl _) h,.refl _⟩⟩

theorem apartIL : ¬ ident ≈β lam ident := by
  intro h
  cases uniqueNF (p:=ident) (q:=lam ident) trivial trivial h

theorem answer (x) : node x ident ≈β node x (lam ident) ↔ Returns x := by
  rw [response]
  exact ⟨fun h => (h.resolve_left apartIL).1,fun h => .inr ⟨h,.inl ⟨.refl _,.refl _⟩⟩⟩

theorem nodeReturns (x t) : Returns (node x t) ↔ node x t ≈β node x ident := by
  rw [node,node,returnIff,sealedIff]
  exact ⟨fun h => ⟨h,.refl _⟩,And.left⟩

theorem readsBack (x t) : Returns (reader ⬝ x ⬝ t) ↔ reader ⬝ x ⬝ t ≈β reader ⬝ x ⬝ ident := by
  rw [returnsConv (compute ..),nodeReturns,changeSides (compute x t) (compute x ident)]

theorem solves : Law reader := by
  intro x
  rw [changeSides (compute ..) (compute ..),answer,readsBack]
  exact .refl _

theorem missesExpansion (x) :
    ¬ reader ⬝ eta (reader ⬝ x ⬝ ident) ⬝ ident ≈β
      reader ⬝ eta (reader ⬝ x ⬝ ident) ⬝ lam ident := by
  rw [changeSides (compute ..) (compute ..),answer]
  intro h
  exact rigidApp (rigidApp rigidLoop _) _ _ (Conv.symm h)

end FrontierResearch.Hierarchy.Rotation
