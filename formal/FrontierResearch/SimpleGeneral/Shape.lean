import FrontierResearch.SimpleGeneral.Equations

/-! The witness uses every binder. Neither side of the first comparison
has an η-redex. Each side of the other comparison has exactly one. -/
namespace FrontierResearch.SimpleGeneral
open T Trace Rows Plotkin Hierarchy
local infixl:72 " ⬝ " => T.ap

open Universal (Full Occurs etaCount countZero countWrap countSpine countExpansion)

theorem fullInput (d : Reader) (n e r) : Full (n+2) (input d n e r) := by
  refine ⟨valid ..,?_⟩
  intro i j
  by_cases l : i ≤ n
  · exact .inl (.inl (Universal.spineUses l))
  · exact .inr (.inl (.inl (.inl (.inl (show i = n+1 by omega)))))

theorem inputCount {d : Reader} (c : EtaFree d.h) (n e r) :
    etaCount (input d n e r) = (if e then 1 else 0) := by
  have ch := (countZero _).mpr c
  have left : etaCount (callback d.h) = 0 := by
    simp only [callback,pack,pair,payload,wk,ren,fixedRen d.ch,etaCount,ch]
    rfl
  have right : etaCount (datum (wk (wk (v (n+1))))) = 0 := rfl
  have guard : etaCount (guardSide d (v (n+1)) (terminal r)) = 0 := by
    cases r <;>
      simp only [guardSide,wrap,call,etaCount,left,right,terminal] <;> rfl
  cases e <;> cases r <;>
    simp only [input,body,call,etaCount,countSpine,guard,version,
      Bool.false_eq_true,↓reduceIte,countExpansion] <;> rfl

theorem prefixedCount {d : Reader} (c : EtaFree d.h) (n e r) :
    etaCount (wrap (n+2) (input d n e r)) = (if e then 1 else 0) := by
  rw [countWrap (by rfl),inputCount c]

/-- Either expanded side adds just one redex to the two clean
sides, both for bodies and for full inputs. -/
theorem sideShape {d : Reader} (c : EtaFree d.h) (n r) :
    Universal.SingleExpansion (n+2) (input d n false false)
      (input d n false true) (input d n true r) :=
  ⟨inputCount c ..,inputCount c ..,inputCount c ..,
    prefixedCount c ..,prefixedCount c ..,prefixedCount c ..⟩

end FrontierResearch.SimpleGeneral
