import FrontierResearch.Finite
import FrontierResearch.Slice
/-! Controls for the change of quantifiers in issue 16. -/
namespace FrontierResearch.Diagram
open T Plotkin Rows Observe
local infixl:72 " ⬝ " => T.ap

/-- Compare b a = b I and b a I = b I I. Both originals accept I.
The encoded implication is strict at first entry J and second entry I. -/
theorem strict {c} (hc : Markers 2 c) :
    ∃ p q u w, CleanInput 2 p ∧ CleanInput 2 q ∧ CleanInput 2 u ∧ CleanInput 2 w ∧
      Closed ident ∧ Solves (wrap 2 p) (wrap 2 q) ident ∧
      Solves (wrap 2 u) (wrap 2 w) ident ∧
      (∀ s, Rows.Enc 2 c p q s → Rows.Enc 2 c u w s) ∧
      ∃ s, Closed s ∧ ¬ Rows.Enc 2 c p q s ∧ Rows.Enc 2 c u w s := by
  let p := v 0 ⬝ v 1
  let q := v 0 ⬝ ident
  let u := p ⬝ ident
  let w := q ⬝ ident
  have all : CleanInput 2 p ∧ CleanInput 2 q ∧ CleanInput 2 u ∧ CleanInput 2 w := by
    simp [CleanInput,Input,Neutral,p,q,u,w,ident,Head]
  obtain ⟨hp,hq,hu,hw⟩ := all
  have i : Closed ident := by simp [Closed,ident]
  have j : Closed second := by simp [Closed,second]
  refine ⟨p,q,u,w,hp,hq,hu,hw,i,?_,?_,?_,?_⟩
  · exact (changeSides (residual ..) (residual ..)).mpr (.refl _)
  · exact (changeSides (residual ..) (residual ..)).mpr (.refl _)
  · intro s
    have r : Reads 2 c s (fun k => s ⬝ c k) := fun _ _ => .refl _
    exact fun e => (encoded hu.1 hw.1 r).mpr (((encoded hp.1 hq.1 r).mp e).app (.refl _))
  · obtain ⟨d,hd,r⟩ := decoder hc
    let a : Env := fun l => if l = 0 then ident else second
    have z : ∀ l, l < 2 → Closed (a l) := by
      intro l _; unfold a; split <;> assumption
    have y := viaReads r a
    refine ⟨_,viaScope hd (tableScope z),?_,?_⟩
    · intro e
      have bad : second ≈β ident :=
        (changeSides (identity second) (identity ident)).mp ((encoded hp.1 hq.1 y).mp e)
      have v := uniqueNF (p:=second) (q:=ident) trivial trivial bad
      contradiction
    · apply (encoded hu.1 hw.1 y).mpr
      have good : second ⬝ ident ≈β ident := (Par.beta (idle _) (idle _)).conv
      exact (changeSides ((identity second).app (.refl ident))
        ((identity ident).app (.refl ident))).mpr (good.trans (identity ident).symm)

/-- A real instance where every successful simulation of the original
failure has to change slot one. The fixed row is inhabited. -/
theorem mustMove :
    ∃ p q x, CleanInput 2 p ∧ CleanInput 2 q ∧ Closed x ∧
      ¬ Solves (wrap 2 p) (wrap 2 q) x ∧ ∀ c, Markers 2 c →
        (∃ s, Closed s ∧ s ⬝ c 1 ≈β x) ∧
        (∃ s, Closed s ∧ ¬ Solves (normalized c p) (normalized c q) s) ∧
        ∀ s, Closed s → ¬ Solves (normalized c p) (normalized c q) s → ¬ (s ⬝ c 1 ≈β x) := by
  obtain ⟨p,q,x,a,b,e,f,hx,fails,agree⟩ := Slice.failure
  refine ⟨p,q,x,⟨a,e⟩,⟨b,f⟩,hx,fails,?_⟩
  intro c hc
  obtain ⟨s,cs,r,_⟩ := four hc (p:=p) (q:=q) (u:=p) (w:=p) ⟨a,bodies e⟩ ⟨b,bodies f⟩ ⟨a,bodies e⟩ ⟨a,bodies e⟩ x
  exact ⟨(agree c hc).1,⟨s,cs,fun k => fails (r.mp ((codes hc a b s).mpr k))⟩,
    fun _ h z y => z ((agree c hc).2 _ h y)⟩

end FrontierResearch.Diagram
