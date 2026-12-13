import FrontierResearch.Diagonal
import FrontierResearch.Reuse.Answer

/-! A recognizer is given syntax. On the promise it returns I or
fails to expose even one lambda. No evaluation oracle is provided. -/
namespace FrontierResearch.Semi
open T Realizers Program Budget DeedProbe Candidate Probe Rows Diagonal Plotkin
local infixl:72 " ⬝ " => T.ap

def Recognizes (D P : T → Prop) :=
  ∃ a, Closed a ∧ ∀ t, D t →
    (P t → a ⬝ tree t ≈β ident) ∧ (¬ P t → Rigid (a ⬝ tree t))

def Flips (D P : T → Prop) (f : T → T) :=
  ∀ z, Closed z → D (f z) ∧ (z ≈β ident → ¬ P (f z)) ∧ (Rigid z → P (f z))

theorem diagonal {D P f} (m : Maps (f : T → T)) (h : Flips D P f) :
    ¬ Recognizes D P := by
  rintro ⟨a,ca,t⟩
  obtain ⟨r,cr,b⟩ := compute (m.comp (arg.node quotation))
  let g := lam (a ⬝ invoke r (v 0))
  let z := g ⬝ tree g
  have cg : Closed g := ⟨bigger ca _,⟨bigger cr _,Nat.zero_lt_succ _⟩,bigger safeI.1 _⟩
  have cz : Closed z := ⟨cg,treeClosed g⟩
  have e : z ≈β a ⬝ tree (f z) := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    simp only [sub,subInvoke,one,fixed ca,fixed cr]
    exact (Conv.refl _).app (b g)
  obtain ⟨d,y,n⟩ := h z cz
  obtain ⟨u,v'⟩ := t _ d
  by_cases j : P (f z)
  · exact y (e.trans (u j)) j
  · exact j (n (transport e (v' j)))

theorem candidate {n c} (hc : Markers (n+2) c) :
    ¬ Recognizes Closed (Point Closed (n+2) c) ∧
    ¬ Recognizes Closed (fun x => ¬ Point Closed (n+2) c x) := by
  have cl : Closed loop := by simp [Closed,loop,delta]
  have ck : Closed (lam loop) := bigger cl _
  constructor
  · apply diagonal arg
    intro z cz
    exact ⟨cz,fun e => headLoss hc cz ⟨1,0,[],by decide,e⟩,
      fun r => constantReturns hc ⟨0,z,cz,.inl r,rfl⟩⟩
  · have m : Maps (fun z => reader (z ⬝ lam loop)) :=
      ((renMaps.comp (arg.node (litTree _).const) |>.use (Maps.lam arg.right.succ)).node
        (litTree _).const).binder
    apply diagonal m
    intro z cz
    have cj : Closed (z ⬝ lam loop) := ⟨cz,ck⟩
    have ct := closedReader cj
    refine ⟨ct,?_,fun r => readerLoss hc cj fun {_ _} h =>
      (cancel (rigidApp r _) (rigidApp r _) h).2⟩
    intro e neg
    have l : reader (z ⬝ lam loop) ≈β lam loop := by
      unfold reader Trace.wk
      rw [fixedRen cj]
      apply Conv.abs
      apply Conv.trans (((e.app (.refl _)).trans (Rows.identity _)).app (.refl _))
      apply Conv.trans (Par.beta (idle _) (idle _)).conv
      rw [fixed cl]
      exact .refl _
    exact neg ((pointInvariant _ _ ct ck l).mpr
      (constantReturns hc ⟨1,loop,cl,.inl rigidLoop,rfl⟩))

end FrontierResearch.Semi
