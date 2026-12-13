import FrontierResearch.ProbeValue

/-! A two-bit readout. A probe can reject some true equalities by
remembering whether a body is precisely one distinguished variable.
Here the first input and the last input have distinct original values. -/
namespace FrontierResearch.FiniteMember
open T Diagram Probe Rows
local infixl:72 " ⬝ " => T.ap

def flag (j i : Nat) := if i = j then 1 else 0

def mark (j : Nat) : T → Nat
  | v i => flag j i
  | _ => 0

def Refines (n : Nat) (c : Env) (j : Nat) (s : T) :=
  ∀ p q, CleanBody (n+2) p → CleanBody (n+2) q →
    (Solves (normalized c p) (normalized c q) s ↔
      Solves (wrap (n+2) p) (wrap (n+2) q) ident ∧ mark j p = mark j q)

variable {n : Nat} {c : Env} {s t : T}

theorem markSplit {j p q} (h : mark j p ≠ mark j q) : p = v j ∨ q = v j := by
  have outside (u) (e : u ≠ v j) : mark j u = 0 := by
    cases u <;> simp_all [mark,flag]
  by_cases e : p = v j
  · exact .inl e
  · exact .inr (Classical.byContradiction fun g => h ((outside _ e).trans (outside _ g).symm))

theorem different (n : Nat) :
    ¬ Solves (wrap (n+2) (v (n+1))) (wrap (n+2) (v 0)) ident := by
  rw [originalRow,sub,sub,first (show Closed ident by simp [Closed,ident]),
    tail (n:=n+1) (by omega)]
  exact fun h => rigidVar 0 _ h.symm

/-- For every pair of input bodies the two answers combine by OR. -/
theorem either (a : Refines n c (n+1) s) (b : Refines n c 0 t)
    {p q} (hp : CleanBody (n+2) p) (hq : CleanBody (n+2) q) :
    Solves (wrap (n+2) p) (wrap (n+2) q) ident ↔
      Solves (normalized c p) (normalized c q) s ∨
      Solves (normalized c p) (normalized c q) t := by
  rw [a _ _ hp hq,b _ _ hp hq]
  refine ⟨fun e => ?_,fun h => h.elim And.left And.left⟩
  by_cases h : mark (n+1) p = mark (n+1) q
  · exact .inl ⟨e,h⟩
  by_cases g : mark 0 p = mark 0 q
  · exact .inr ⟨e,g⟩
  have z := markSplit g
  rcases markSplit h with rfl|rfl <;> rcases z with z|z
  · cases z
  · exact (different n (z ▸ e)).elim
  · exact (different n (z ▸ Conv.symm e)).elim
  · cases z

theorem joint (a : Refines n c (n+1) s) (b : Refines n c 0 t) :
    Sufficient (CleanBody (n+2)) (n+2) c ident [s,t] := by
  intro p q u w hp hq hu hw bits
  rw [either a b hp hq,either a b hu hw]
  exact or_congr (bits s (by simp)) (bits t (by simp))

/-- Both witnesses avoid a boundary η redex, even at arity two. -/
theorem witness {j} (hj : j = n+1 ∨ j = 0) :
    ∃ p q, CleanInput (n+2) p ∧ CleanInput (n+2) q ∧
      Solves (wrap (n+2) p) (wrap (n+2) q) ident ∧ mark j p ≠ mark j q := by
  rcases hj with rfl|rfl
  · refine ⟨v (n+1),v (n+1) ⬝ v (n+1),
      ⟨Arities.firstInput _,Arities.firstEtaFree _⟩,
      ⟨Arities.duplicateInput _,Arities.duplicateEtaFree _⟩,?_,by simp [mark,flag]⟩
    rw [originalRow,sub,sub,sub,first (show Closed ident by simp [Closed,ident])]
    exact (identity _).symm
  · have h : CleanInput (n+2) (double n) :=
      wholeOfRoot (by simp [double,CleanBody,Input,Neutral,Head]) rfl
    exact ⟨_,_,h,(controls n ident).1,originalRow.mpr (doubleAt n),by simp [double,mark,flag]⟩

theorem alone {j} (hj : j = n+1 ∨ j = 0) (a : Refines n c j s) :
    ¬ Sufficient (CleanInput (n+2)) (n+2) c ident [s] := by
  obtain ⟨p,q,hp,hq,e,bad⟩ := witness hj
  obtain ⟨u,w,_,no⟩ := controls n ident
  intro h
  exact no ((h _ _ _ _ hp hq u w (by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    rw [a _ _ hp.body hq.body,a _ _ u.body w.body]
    exact iff_of_false (fun k => bad k.2) (fun k => no k.1))).mp e)

end FrontierResearch.FiniteMember
