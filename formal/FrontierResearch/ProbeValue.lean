import FrontierResearch.ProbeFamily

/-! Knowing the complete class of a reading is strictly more information
than one equality bit. The counterexample is itself a closed probe. -/
namespace FrontierResearch.Probe
open T Diagram Rows
local infixl:72 " ⬝ " => T.ap

/-- An exact test for equality of the bodies as syntax. -/
theorem syntaxProbe {m c} (hc : Markers m c) :
    ∃ s, Closed s ∧ ∀ p q, CleanBody m p → CleanBody m q →
      (sub (readings s c) p ≈β sub (readings s c) q ↔ p = q) := by
  obtain ⟨u,cl,e⟩ := uniformRow m v
  obtain ⟨d,hd,r⟩ := Observe.decoder hc
  let s := via d (table m u)
  refine ⟨s,viaScope hd (tableScope (fun i _ => cl i)),fun p q a b => ?_⟩
  have h := (encoded a.1 b.1 (a:=readings s c) (fun _ _ => .refl _)).symm.trans
    ((encoded a.1 b.1 (viaReads r u)).trans (e p q a b))
  rw [subId,subId] at h
  exact h.trans ⟨uniqueNF a.1.2.2 b.1.2.2,fun k => k ▸ .refl _⟩

/-- The reverse map works for every candidate, even on the larger domain.
The bit fails at the identity even on the smaller domain. -/
theorem valueInsufficient {n c} (hc : Markers (n+2) c) :
    ∃ s, Closed s ∧
      (∀ x, Extends (fun y t =>
        column (n+2) (row (n+1) x) (readings s c) (fun _ => True) t y)) ∧
      ¬ Sufficient (CleanInput (n+2)) (n+2) c ident [s] := by
  obtain ⟨s,cl,e⟩ := syntaxProbe hc
  refine ⟨s,cl,fun x => (extendsIff _).mpr ?_,fun h => ?_⟩
  · intro a b u w i j k
    obtain ⟨p,hp,rfl,rfl⟩ := (columnIff (allBodies _)).mp i
    obtain ⟨q,hq,rfl,rfl⟩ := (columnIff (allBodies _)).mp j
    obtain rfl := (e p q hp hq).mp k
    exact .refl _
  · have p : CleanInput (n+2) (double n) :=
      wholeOfRoot (by simp [double,CleanBody,Input,Neutral,Head]) rfl
    have q := (controls n ident).1
    have y : sub (row (n+1) ident) (double n) ≈β sub (row (n+1) ident) (v 0) :=
      doubleAt n
    have bad := (e _ _ p.body q.body).mp (((wholeIff hc).mp h _ _ p q).mpr y)
    contradiction

/-- Even unequal readings A,B satisfying A B = B and all three old
necessary conditions may fail. A must also act as identity on itself. -/
theorem leftUnitInsufficient {n c} (hc : Markers (n+2) c) :
    ∃ s a b, Closed s ∧ s ⬝ c (n+1) ≈β a ∧ s ⬝ c n ≈β b ∧
      ¬ a ≈β ident ∧ InfiniteOrder b ∧ ¬ Absorbs b ∧
      ¬ a ≈β b ∧ a ⬝ b ≈β b ∧ ¬ a ⬝ a ≈β a ∧
      ¬ Sufficient (CleanInput (n+2)) (n+2) c ident [s] := by
  obtain ⟨u,cl,ok⟩ := singleton hc ident
  obtain ⟨_,inf,live⟩ := forced hc cl ok
  let b := u ⬝ c n
  let a := lam b
  have cb : Closed b := ⟨cl,hc.closed n (by omega)⟩
  have ca : Closed a := Plotkin.bigger cb 1
  have act (t) : a ⬝ t ≈β b := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed cb]
    exact .refl _
  have diff : ¬ a ≈β b := fun h => live fun t => (h.symm.app (.refl t)).trans (act t)
  have fail : ¬ a ⬝ a ≈β a := fun h => diff (h.symm.trans (act _))
  let entries : Env := fun i => if i = n+1 then a else b
  have closed (i) (_ : i < n+2) : Closed (entries i) := by
    unfold entries
    split <;> assumption
  obtain ⟨d,cd,r⟩ := Observe.decoder hc
  let s := via d (table (n+2) entries)
  have h₁ : s ⬝ c (n+1) ≈β a := by
    simpa [s,entries] using viaReads r entries (n+1) (by omega)
  have h₂ : s ⬝ c n ≈β b := by
    simpa [s,entries] using viaReads r entries n (by omega)
  refine ⟨s,a,b,viaScope cd (tableScope closed),h₁,h₂,?_,inf,live,diff,act _,fail,?_⟩
  · intro h
    exact fail ((h.app (.refl _)).trans (identity _))
  · intro h
    have p : CleanInput (n+2) (v (n+1)) :=
      ⟨Arities.firstInput _,Arities.firstEtaFree _⟩
    have q := wholeOfRoot (cleanApp p.body p.1.1 p.1.2.2 p.body.2)
      (show Universal.rootEta (v (n+1) ⬝ v (n+1)) = 0 from rfl)
    have y : sub (row (n+1) ident) (v (n+1) ⬝ v (n+1)) ≈β
        sub (row (n+1) ident) (v (n+1)) := by
      simp only [sub,first (show Closed ident by simp [Closed,ident])]
      exact identity _
    have e := ((wholeIff hc).mp h _ _ q p).mpr y
    exact fail (((h₁.app h₁).symm.trans e).trans h₁)

end FrontierResearch.Probe
