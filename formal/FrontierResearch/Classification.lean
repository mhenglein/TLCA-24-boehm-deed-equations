import FrontierResearch.Arities
import FrontierResearch.Finite

/-! Classification at fixed ordered positive arities. m and n count
arguments *after* the first, so lengths are m+1 and n+1. -/
namespace FrontierResearch.Arities
open T Diagram

/-- c 0 is the first source marker, c 1 the second, at every length. -/
def slots (m : Nat) (c : Env) : Env := fun i => c (m-i)

def encoded (m n : Nat) (c : Env) (p q s : T) :=
  Solves (normalized (slots m c) p) (normalized (slots n c) q) s

def Determines (P : Nat → T → Prop) (m n : Nat) (c : Env) : Prop :=
  ∀ p q u w, P (m+1) p → P (n+1) q → P (m+1) u → P (n+1) w →
    (∀ s, Closed s → (encoded m n c p q s ↔ encoded m n c u w s)) →
    ∀ x, Closed x → (Solves (wrap (m+1) p) (wrap (n+1) q) x ↔
      Solves (wrap (m+1) u) (wrap (n+1) w) x)

theorem restrictDomain {P Q m n c} (h : Determines P m n c)
    (incl : ∀ {k p}, Q k p → P k p) : Determines Q m n c :=
  fun p q u w a b d e => h p q u w (incl a) (incl b) (incl d) (incl e)

/-- Both comparisons are reflexive on the code side, even on open probes. -/
theorem agreeEverywhere (m n c s) :
    encoded m n c (firstBody m) (firstBody n) s ∧
    encoded m n c (duplicateBody m) (duplicateBody n) s := by
  simp only [encoded,Solves,normalized,firstBody,duplicateBody,sub,tapped,slots,Nat.sub_self]
  exact ⟨.refl _,.refl _⟩

theorem lengths {m n c} (h : Determines CleanInput m n c) : m = n := by
  have eq := h (firstBody m) (firstBody n) (duplicateBody m) (duplicateBody n)
    ⟨firstInput _,firstEtaFree _⟩ ⟨firstInput _,firstEtaFree _⟩
    ⟨duplicateInput _,duplicateEtaFree _⟩ ⟨duplicateInput _,duplicateEtaFree _⟩
    (fun s _ => iff_of_true (agreeEverywhere m n c s).1 (agreeEverywhere m n c s).2)
    selfLambda selfLambdaClosed
  rcases Nat.lt_trichotomy m n with lt | same | gt
  · exact (firstOriginalFails lt (eq.mpr (duplicateOriginalSolves m n))).elim
  · exact same
  · exact (firstOriginalFails gt (eq.mpr (duplicateOriginalSolves m n)).symm).elim

theorem cleanBodies {m n c} (h : Markers (m+1) (slots m c)) :
    Determines CleanBody m n c ↔ m = n := by
  constructor
  · intro d
    exact lengths (restrictDomain d CleanInput.body)
  · rintro rfl p q u w a b e f j x _
    exact ⟨bodyInclusion h a b e f (fun s cs => (j s cs).mp) x,
      bodyInclusion h e f a b (fun s cs => (j s cs).mpr) x⟩

theorem cleanInputs {m n c} (h : Markers (m+1) (slots m c)) :
    Determines CleanInput m n c ↔ m = n :=
  ⟨lengths,fun eq => restrictDomain ((cleanBodies h).mpr eq) CleanInput.body⟩

theorem diagonal {m c} (h : Markers (m+1) (slots m c)) :
    Determines Input m m c ↔ Rows.Determines (m+1) (slots m c) := by
  constructor
  · intro d p q u w a b f g j
    exact d p q u w a b f g (fun s cs =>
      (codes h a b s).symm.trans ((j s cs).trans (codes h f g s)))
  · intro d p q u w a b f g j
    exact d p q u w a b f g (fun s cs =>
      (codes h a b s).trans ((j s cs).trans (codes h f g s).symm))

theorem general {m n c} (h : Markers (m+1) (slots m c)) :
    Determines Input m n c ↔ m = 0 ∧ n = 0 := by
  constructor
  · intro d
    have eq := lengths (restrictDomain d (fun z => z.1))
    subst n
    have one := (Rows.classification (Nat.zero_lt_succ m) h).mp ((diagonal h).mp d)
    omega
  · rintro ⟨rfl,rfl⟩
    exact (diagonal h).mpr (Rows.oneSlot _)

end FrontierResearch.Arities
