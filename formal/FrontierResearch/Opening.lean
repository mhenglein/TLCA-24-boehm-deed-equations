import FrontierResearch.Inspect

namespace FrontierResearch.Observe
open T Plotkin Trace Universal
local infixl:72 " ⬝ " => T.ap

theorem occRen {i t} (r) (h : Occurs i t) : Occurs (r i) (ren r t) := by
  induction t generalizing i r with
  | v j => exact congrArg r (show i = j from h)
  | ap _ _ a b => exact Or.imp (a r) (b r) h
  | lam _ ih => exact ih (i:=i+1) (up r) h

theorem occPre {i t r} (h : Occurs i (ren r t)) : ∃ j, Occurs j t ∧ i = r j := by
  induction t generalizing i r with
  | v j => exact ⟨j,rfl,h⟩
  | ap _ _ a b =>
    rcases h with l|l
    · obtain ⟨j,d,u⟩ := a l
      exact ⟨j,.inl d,u⟩
    · obtain ⟨j,d,u⟩ := b l
      exact ⟨j,.inr d,u⟩
  | lam _ ih =>
    obtain ⟨j,d,u⟩ := ih (r:=up r) (i:=i+1) h
    cases j with
    | zero => contradiction
    | succ j => exact ⟨j,d,Nat.succ.inj u⟩

theorem renSame {t r} (a : ∀ i, Occurs i t → r i = i) : ren r t = t := by
  induction t generalizing r with
  | v i => exact congrArg v (a i rfl)
  | ap _ _ u w =>
    rw [ren,u (fun i h => a _ (.inl h)),w (fun i h => a _ (.inr h))]
  | lam p ih =>
    rw [ren,ih (by intro i hi; cases i with
      | zero => rfl
      | succ j => exact congrArg Nat.succ (a j hi))]

theorem absent {x} : (¬ Occurs 0 x) ↔ ∃ t, x = wk t := by
  constructor
  · intro h
    refine ⟨ren (unbind 0) x,?_⟩
    rw [wk,renRen]
    exact (renSame (by intro i hi; cases i; exact (h hi).elim; rfl)).symm
  · rintro ⟨t,rfl⟩ d
    obtain ⟨_,_,e⟩ := occPre d
    contradiction

theorem etaAbs (p) : EtaFree (lam p) ↔ EtaFree p ∧ ∀ f, p = f ⬝ v 0 → Occurs 0 f := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,?_⟩
    rintro f rfl
    apply Classical.byContradiction
    intro a
    obtain ⟨u,rfl⟩ := absent.mp a
    exact h u rfl
  · rintro ⟨e,h⟩
    exact ⟨e,fun f g => absent.mpr ⟨f,rfl⟩ (h _ g)⟩

theorem freeRen {p} (a : EtaFree p) (r) : EtaFree (ren r p) := by
  induction p generalizing r with
  | v => trivial
  | ap _ _ f t => exact ⟨f a.1 r,t a.2 r⟩
  | lam p ih =>
    rw [ren,etaAbs]
    refine ⟨ih a.1 _,?_⟩
    intro g e
    cases p with
    | v | lam => contradiction
    | ap f t =>
      obtain ⟨rfl',u⟩ := ap.inj e
      subst g
      have z : t = v 0 := by
        cases t with
        | v i => cases i <;> simp_all only [ren,up,v.injEq,Nat.succ_ne_zero]
        | ap | lam => contradiction
      subst t
      exact occRen (i:=0) (up r) (((etaAbs _).mp a).2 f rfl)

theorem joint {p q r s} (e : ren r p = ren r q) (d : ren s p = ren s q)
    (h : ∀ i j, r i = r j → s i = s j → i = j) : p = q := by
  induction p generalizing q r s with
  | v i =>
    cases q with
    | v j => exact congrArg v (h i j (v.inj e) (v.inj d))
    | lam | ap => contradiction
  | ap _ _ a b =>
    cases q with
    | v | lam => contradiction
    | ap => rw [a (ap.inj e).1 (ap.inj d).1 h,b (ap.inj e).2 (ap.inj d).2 h]
  | lam _ ih =>
    cases q with
    | v | ap => contradiction
    | lam =>
      refine congrArg lam (ih (lam.inj e) (lam.inj d) ?_)
      intro i j a b
      cases i <;> cases j <;> first | rfl | contradiction |
        exact congrArg Nat.succ (h _ _ (Nat.succ.inj a) (Nat.succ.inj b))

theorem twoNames {n p q} (a : ren (unbind n) p = ren (unbind n) q)
    (b : ren (unbind (n+1)) p = ren (unbind (n+1)) q) : p = q := by
  apply joint a b
  intro i j h g
  cases i <;> cases j <;> simp [unbind] at * <;> omega

theorem probeHead {t} (h : Head t) (i) : probe i t = t ⬝ v i := by
  cases t with
  | lam => exact (h _ rfl).elim
  | _ => rfl

theorem mixed {p q n} (a : EtaFree (lam p)) (b : Head q)
    (u : probe n (lam p) = probe n q) (w : probe (n+1) (lam p) = probe (n+1) q) : False := by
  have f (i) : ren (unbind i) (wk q ⬝ v 0) = probe i q := by
    rw [probeHead b,ren,wk,renRen]
    exact congrArg (fun t => t ⬝ v i) (renSame (by intros; rfl))
  apply a.2 q
  exact twoNames (u.trans (f _).symm) (w.trans (f _).symm)

theorem notHead {p} (h : ¬ Head p) : ∃ t, p = lam t := by
  obtain ⟨t,k⟩ := Classical.not_forall.mp h
  exact ⟨t,Classical.byContradiction k⟩

theorem recoverProbes {p q n} (a : EtaFree p) (b : EtaFree q)
    (u : probe n p = probe n q) (w : probe (n+1) p = probe (n+1) q) : p = q := by
  by_cases h : Head p
  · by_cases g : Head q
    · rw [probeHead h,probeHead g] at u
      exact (ap.inj u).1
    · obtain ⟨t,rfl⟩ := notHead g
      exact (mixed b h u.symm w.symm).elim
  · obtain ⟨t,rfl⟩ := notHead h
    by_cases g : Head q
    · exact (mixed a g u w).elim
    · obtain ⟨s,rfl⟩ := notHead g
      exact congrArg lam (twoNames u w)

end FrontierResearch.Observe
