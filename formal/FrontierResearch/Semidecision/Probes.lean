import FrontierResearch.Semidecision.Compile

namespace FrontierResearch.Semi
open T Rows Probe Diagram Program Diagonal DeedProbe Information
local infixl:72 " ⬝ " => T.ap

/-- Any syntactic promise containing the clean deeds admits the same
diagonal, since compilation preserves the observed bit. -/
theorem deed {m c x good D f} (hc : Markers m c)
    (clean : ∀ p, good p → CleanBody m p) (dom : ∀ s, CleanDeed s → D s)
    (g : Maps f) (h : Flips Closed (Enough good m c x) f) :
    ¬ Recognizes D (Enough good m c x) := by
  obtain ⟨xs,r⟩ := DeedProbe.common hc.closed hc.nf
  apply diagonal ((wrapper xs).comp g)
  intro z cz
  obtain ⟨a,b,d⟩ := h z cz
  have e : Enough good m c x (wrapProbe xs (f z)) ↔ Enough good m c x (f z) :=
    Diagonal.replace fun _ _ u w => sameBit hc r a (clean _ u).1 (clean _ w).1
  exact ⟨dom _ (isDeed a r.1),fun j => mt e.mp (b j),fun j => e.mpr (d j)⟩

/-- A fixed discordant pair suffices. The eraser makes it agree. -/
theorem sufficient {n c x D good} (hc : Markers (n+2) c) (hx : Closed x)
    (dom : ∀ s, CleanDeed s → D s)
    (clean : ∀ p, good p → CleanBody (n+2) p)
    (left : good (v 0)) (right : good (v 0 ⬝ v 0)) :
    ¬ Recognizes D (Enough good (n+2) c x) := by
  obtain ⟨f,m,h⟩ := program hc hx
  apply deed hc clean dom m
  intro z cz
  obtain ⟨a,b⟩ := h z cz
  refine ⟨a,?_,?_⟩
  · intro e yes
    obtain ⟨_,_,p,q⟩ := Probe.controls n x
    apply q
    refine (yes _ _ _ _ left left left right ?_).mp p
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    refine iff_of_true (.refl _) ((b _ _ (clean _ left) (clean _ right)).mpr ?_)
    simp only [sub,tail (show 0 < n+1 by omega)]
    have v' := erase e (v 0)
    exact v'.trans (((v'.app v').trans (Rows.identity ident)).symm)
  · intro r
    have cl : Closed (head z) := ⟨cz,by simp [constI,ident]⟩
    have t : Exact (n+2) c x (f z) :=
      fun p q j k => (b _ _ j k).trans
        ((reflect cl (rigidApp r _) _ _).trans originalRow.symm)
    exact fun _ _ _ _ j k u w => t.sufficient _ _ _ _
      (clean _ j) (clean _ k) (clean _ u) (clean _ w)

def Separating (good : T → Prop) (m : Nat) (x : T) :=
  ∀ p q, good p → good q → Solves (wrap m p) (wrap m q) x → p = q

/-- A normal term instantiated by rigid terms exposes only finitely many lambdas. -/
theorem finiteOrder {s : Env} (r : ∀ i, Rigid (s i)) {p} (a : Normal p) :
    ∃ d t, sub s p = wrap d t ∧ Rigid t := by
  induction p generalizing s with
  | v i => exact ⟨0,_,rfl,r i⟩
  | ap f t => exact ⟨0,_,rfl,Reuse.neutral r (p:=f ⬝ t) ⟨by simp [Head],a⟩⟩
  | lam p ih =>
    have l : ∀ i, Rigid (ext s i) := by
      intro i
      cases i with
      | zero => exact rigidVar _
      | succ i =>
        intro b e
        have j := e.inst (one ident)
        rw [show sub (one ident) (ext s (i+1)) = s i from Trace.dropWk ..] at j
        exact r i _ j
    obtain ⟨d,t,e,k⟩ := ih l a
    exact ⟨d+1,t,congrArg lam e,k⟩

theorem noReturn {b u} (r : Rigid b) (j : InfiniteOrder u) : Reuse.NoReturn (b ⬝ u) := by
  intro f a nf h
  have k : ∀ _ : Nat, Rigid (b ⬝ u) := fun _ => rigidApp r _
  have e := (cancel r (Reuse.neutral (s:=fun _ => b ⬝ u) k ⟨nf.1,nf.2.1⟩) h).2
  obtain ⟨d,t,y,l⟩ := finiteOrder (s:=fun _ => b ⬝ u) k nf.2.2
  obtain ⟨p,g⟩ := j (d+1)
  rw [y] at e
  exact l _ ((wrap_iff d t (lam p)).mp (by
    have a : ∀ k, wrap k (lam p) = wrap (k+1) p := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => exact congrArg lam ih
    rw [a]
    exact e.symm.trans g))

def gate (t u z : T) := z ⬝ lam t ⬝ u

theorem separator {n c u z t} (hc : Markers (n+2) c) (cg : Closed (gate t u z))
    (a : Rigid z) (b : InfiniteOrder u) {p q} (j : Input (n+2) p) (k : Input (n+2) q) :
    Solves (normalized c p) (normalized c q) (gate t u z) ↔ p = q := by
  have r := rigidApp (rigidApp a (lam t)) u
  have l := noReturn (rigidApp a (lam t)) b
  refine ⟨fun e => Reuse.separates cg r l _ p q j k
    ((Reuse.reuse hc cg r l p q j k).mpr ((codes hc j k _).mpr e)),?_⟩
  rintro rfl
  exact .refl _

end FrontierResearch.Semi
