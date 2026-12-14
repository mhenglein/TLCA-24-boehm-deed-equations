import FrontierResearch.Hierarchy.PointSupport

/-! Exactly when each rigid argument may be renamed separately without
losing any true comparison, including in contexts with redexes. -/
namespace FrontierResearch.Hierarchy.Seeds
open T Trace Universal Observe

abbrev Colors := Nat → Nat → Nat

def Separate (c : Colors) := ∀ i j x y, c i x = c j y → x = y
def recolor (σ : Env) (c : Colors) : Env := fun i => ren (c i) (σ i)

/-- There is a presentation of the ith term using the jth essentially. -/
def Edge (σ : Env) (i j : Nat) := ∃ p, σ i ≈β sub σ p ∧ Essential j p
def Consistent (σ : Env) (c : Colors) :=
  ∀ i j x, Edge σ i j → Essential x (σ j) → c i x = c j x

variable {σ τ : Env} {c : Colors} {p : T} {i j x : Nat}

theorem smaller (h : Hard σ) (e : Edge σ i j) (u : Essential x (σ j)) :
    Essential x (σ i) := by
  obtain ⟨_,a,b⟩ := e
  exact Essential.congr (pushed h b u) a.symm

theorem hardRen {p} (h : Rows.Rigid p) (r) : Rows.Rigid (ren r p) := by
  rintro t ⟨_,_,_,a,b⟩
  obtain ⟨z,e,j⟩ := backRen a
  obtain ⟨_,g,_⟩ := peelLam b
  rw [g] at j
  cases z with
  | v | ap => contradiction
  | lam => exact h _ e.conv

theorem forced (hσ : Hard σ) (d : Separate c) (h : Transfer σ (recolor σ c)) :
    Consistent σ c := by
  rintro i j x ⟨p,e,u⟩ w
  have a : ren (c i) (σ i) ≈β sub (recolor σ c) p := h (v i) p e
  obtain ⟨_,_,t,k,l⟩ := a
  have hard : Hard (recolor σ c) := by
    intro i
    exact hardRen (hσ i) _
  have o : Occurs (c j x) t := pushed hard u (w.renaming (c j)) l
  obtain ⟨y,_,f⟩ := occPre (preRun k o)
  exact (d j i x y f).symm ▸ f.symm

theorem sameRen {r s : Nat → Nat} (a : ∀ x, Occurs x p → r x = s x) : ren r p = ren s p := by
  induction p generalizing r s with
  | v i => exact congrArg v (a _ rfl)
  | ap _ _ l m => rw [ren,ren,l (fun _ e => a _ (.inl e)),m (fun _ e => a _ (.inr e))]
  | lam _ b =>
    apply congrArg lam
    apply b
    intro i h
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (a i h)

theorem essentialRen {r s : Nat → Nat} (a : ∀ x, Essential x p → r x = s x) :
    ren r p ≈β ren s p := by
  obtain ⟨n,q,k,u⟩ := minimal p
  refine ⟨n,n,_,k.map (ren r) (fun h => h.rename _),?_⟩
  rw [sameRen (r:=r) (p:=q) (s:=s) (fun x e => a _ (u x e))]
  exact k.map _ (fun h => h.rename _)

theorem Consistent.preserves (a : Consistent σ c) : Present σ (recolor σ c) := by
  intro i p e
  obtain ⟨_,q,k,u⟩ := minimal p
  have d := e.trans (k.inst σ).conv
  have f := d.map (ren (c i)) (fun j => j.rename _)
  rw [renSub] at f
  apply Conv.trans f
  apply Conv.trans _ (k.inst (recolor σ c)).conv.symm
  apply restricted
  intro j h
  exact essentialRen (fun x => a i j x ⟨p,e,u _ h⟩)

theorem colorIff (h : Hard σ) (d : Separate c) :
    Transfer σ (recolor σ c) ↔ Consistent σ c :=
  ⟨forced h d,fun a => (transferIff h _).mpr a.preserves⟩

/-- No private name is needed. Distinct supports may overlap provided
neither is contained in the other. -/
theorem antichain (h : Hard σ)
    (a : ∀ i j, (∀ x, Essential x (σ j) → Essential x (σ i)) → i = j)
    (c : Colors) : Transfer σ (recolor σ c) := by
  apply (transferIff h _).mpr
  apply Consistent.preserves
  intro i j x e _
  rw [a i j fun _ => smaller h e]


theorem essentialSub {l r : Env} (a : ∀ x, Essential x p → l x ≈β r x) :
    sub l p ≈β sub r p := by
  obtain ⟨_,q,k,u⟩ := minimal p
  exact (k.inst _).conv.trans ((restricted (fun x e => a _ (u x e))).trans (k.inst _).conv.symm)

/-- Inside each packet, even a replacement by active terms is permitted
if shared essential names agree along presentation edges. -/
theorem substitute (h : Hard σ) (w : Nat → Env)
    (a : ∀ i j x, Edge σ i j → Essential x (σ j) → w i x ≈β w j x) :
    Transfer σ (fun i => sub (w i) (σ i)) := by
  apply (transferIff h _).mpr
  intro i p e
  obtain ⟨_,q,k,u⟩ := minimal p
  have f := (e.trans (k.inst σ).conv).inst (w i)
  rw [subSub] at f
  apply Conv.trans f
  apply Conv.trans _ (k.inst _).conv.symm
  apply restricted
  intro j b
  exact essentialSub (fun x => a i j x ⟨p,e,u _ b⟩)

theorem independent (h : Hard σ)
    (a : ∀ i j, (∀ x, Essential x (σ j) → Essential x (σ i)) → i = j)
    (w : Nat → Env) : Transfer σ (fun i => sub (w i) (σ i)) := by
  apply substitute h
  intro i j x e _
  rw [a i j fun _ => smaller h e]
  exact .refl _

/-- All substitutions are possible exactly when any edge to a
different index has a target with empty essential support. -/
theorem independentIff (h : Hard σ) :
    (∀ w : Nat → Env, Transfer σ (fun i => sub (w i) (σ i))) ↔
    ∀ i j x, Edge σ i j → Essential x (σ j) → i = j := by
  constructor
  · intro a i j x e g
    have eq : (fun i => sub (fun x => v (Diagram.index i x)) (σ i)) =
        recolor σ Diagram.index := by
      funext k
      have u := renSub (σ k) (Diagram.index k) v
      simpa only [subId,ren,recolor] using u.symm
    have y := a (fun i x => v (Diagram.index i x))
    rw [eq] at y
    have d : Separate Diagram.index := fun _ _ _ _ l => (Diagram.indexInj l).2
    exact (Diagram.indexInj (forced h d y _ _ _ e g)).1
  · intro b w
    apply substitute h
    intro i j x e g
    rw [b i j x e g]
    exact .refl _

end FrontierResearch.Hierarchy.Seeds
