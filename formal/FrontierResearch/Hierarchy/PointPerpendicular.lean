import FrontierResearch.Hierarchy.PointFilling

/-! The open perpendicular lines argument of Endrullis and de Vrijer,
Reduction Under Substitution (2008), Lemma 21 and Theorem 22.
A test retains one external name and permits different fillings
at other occurrences, including occurrences under binders. -/
namespace FrontierResearch.Hierarchy.Erasure
open T Rows Trace Layer
local infixl:72 " ⬝ " => T.ap

variable {allowed : Nat → Prop} {n d i : Nat} {p q r : T}

/-- As in Probe.Mask.step, a redex activated by an inserted
value can be hidden by extending the marked application. -/
theorem Patch.lift (h : Patch allowed n p q) (a : Par q r) :
    ∃ s, Par p s ∧ Patch allowed n s r := by
  induction a generalizing n p with
  | var => exact ⟨_,idle _,h⟩
  | abs _ ih =>
    cases h with
    | wild e j => exact ⟨_,idle _,.wild e j⟩
    | abs f =>
      obtain ⟨_,g,k⟩ := ih f
      exact ⟨_,.abs g,.abs k⟩
  | app _ _ l r =>
    cases h with
    | wild e j => exact ⟨_,idle _,.wild e j⟩
    | app f b =>
      obtain ⟨_,g,k⟩ := l f
      obtain ⟨_,c,t⟩ := r b
      exact ⟨_,.app g c,.app k t⟩
  | beta _ _ l r =>
    cases h with
    | wild e j => exact ⟨_,idle _,.wild e j⟩
    | app f b =>
      cases f with
      | wild e j => exact ⟨_,idle _,.wild e (.app j)⟩
      | abs f =>
        obtain ⟨_,g,k⟩ := l f
        obtain ⟨_,c,t⟩ := r b
        exact ⟨_,.beta g c,k.beta t⟩

theorem Patch.path (h : Patch allowed n p q) (a : Run i q r) :
    ∃ s, Run i p s ∧ Patch allowed n s r := by
  induction a generalizing p with
  | nil => exact ⟨_,.nil,h⟩
  | step f _ ih =>
    obtain ⟨_,g,k⟩ := h.lift f
    obtain ⟨_,c,t⟩ := ih k
    exact ⟨_,.step g c,t⟩

def ExceptAt (i n : Nat) := Patch (fun j => j ≠ i) n
def Covered (d n : Nat) (p : T) :=
  ∀ i, i < d → ∃ q, ExceptAt i n p q ∧ Scope n q

theorem Covered.later (g : Covered d n p) (h : Run i p q) : Covered d n q := by
  intro j hj
  obtain ⟨_,l,r⟩ := g j hj
  obtain ⟨_,a,b⟩ := l.run h
  exact ⟨_,b,Interpolate.runScope r a⟩

theorem Hidden.clash (e : Hidden (i+n) p) (g : Scope n p) : False := by
  have w : Scope (i+n) (over 0 p) := scopeRen g (fun k hk => by omega)
  rw [overZero] at w
  exact e.outside w

/-- In an application, inspect the operator before the operand.
The first external head could not be hidden in its own test. -/
theorem Covered.small (g : Covered d n p) (h : Scope (d+n) p) : Scope n p := by
  induction p generalizing n with
  | v j =>
    by_cases b : j < n
    · exact b
    have a : j < d+n := h
    obtain ⟨_,e,l⟩ := g (j-n) (by omega)
    cases e with
    | name => exact l
    | wild z k =>
      cases k
      exact (z (by omega)).elim
  | lam p ih =>
    apply ih (n:=n+1) _ (by rw [← Nat.add_assoc]; exact h)
    intro i hi
    obtain ⟨_,e,l⟩ := g i hi
    cases e with
    | abs e => exact ⟨_,e,l⟩
    | @wild _ _ _ j z k =>
      cases k with
      | abs f =>
        refine ⟨v 0,.wild z ?_,Nat.zero_lt_succ _⟩
        rw [← Nat.add_assoc]
        exact f
  | ap p q l r =>
    have a : Scope n p := by
      apply l _ h.1
      intro i hi
      obtain ⟨_,e,b⟩ := g i hi
      cases e with
      | app f _ => exact ⟨_,f,b.1⟩
      | wild z k =>
        cases k with
        | app f => exact ⟨_,.wild z f,b⟩
    refine ⟨a,r ?_ h.2⟩
    intro i hi
    obtain ⟨_,e,b⟩ := g i hi
    cases e with
    | app _ f => exact ⟨_,f,b.2⟩
    | wild _ k =>
      cases k with
      | app f => exact (f.clash a).elim

def Lines (d n : Nat) (p : T) :=
  ∀ i, i < d → ∃ q, ExceptAt i n p q ∧ Within n q

theorem Lines.together (a : Lines d n p) : ∃ j q, Run j p q ∧ Covered d n q := by
  induction d with
  | zero => exact ⟨0,p,.nil,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ d ih =>
    obtain ⟨_,_,u,g⟩ := ih (fun i hi => a i (by omega))
    obtain ⟨_,k,_,⟨_,_,_,f,b⟩,w⟩ := a d (by omega)
    obtain ⟨_,e,t⟩ := k.path f
    obtain ⟨_,l,r⟩ := grid u e
    refine ⟨_,_,u.cat l,?_⟩
    intro i hi
    by_cases j : i < d
    · exact g.later l i j
    have same : i = d := by omega
    subst i
    obtain ⟨_,x,y⟩ := t.run r
    exact ⟨_,y,Interpolate.runScope (Interpolate.runScope w b) x⟩

theorem perpendicular (g : Scope (d+n) p) (a : Lines d n p) : Within n p := by
  obtain ⟨_,_,j,h⟩ := a.together
  exact ⟨_,j.conv,h.small (Interpolate.runScope g j)⟩

end FrontierResearch.Hierarchy.Erasure
