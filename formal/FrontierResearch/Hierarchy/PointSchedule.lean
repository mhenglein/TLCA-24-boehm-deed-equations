import FrontierResearch.Hierarchy.PointFixed
import FrontierResearch.Hierarchy.Bounds

/-! A single represented map from indices to the readers of the
finite-column construction. It builds syntax, including the program
for the two sample streams. No index-dependent choice of program. -/
namespace FrontierResearch.Hierarchy.Columns
open T Program Realizers Budget Commands Layer Candidate
local infixl:72 " ⬝ " => T.ap

def source (f : Sizes) (j : Nat) :=
  let a := Enumerate.diag j
  let b := Enumerate.diag a.2
  if a.1 < f b.1 b.2 then packet b.1 (closedTerm a.1) else ident

theorem validSource (f j) : Special f (source f j) := by
  unfold source
  dsimp only
  split
  · exact .inr ⟨_,_,_,‹_›,rfl⟩
  · exact .inl rfl

theorem atIndex (f : Sizes) (n i k) :
    source f (Enumerate.pairCode (Enumerate.pairCode k n) i) =
      if i < f n k then packet n (closedTerm i) else ident := by
  simp only [source,Enumerate.diag_pair]

theorem covers {f t} (h : Special f t) : ∃ j, source f j = t := by
  rcases h with rfl|⟨n,i,k,l,rfl⟩
  · exact ⟨_,(atIndex f 0 (f 0 0) 0).trans (if_neg (Nat.lt_irrefl _))⟩
  · exact ⟨_,(atIndex f n i k).trans (if_pos l)⟩

theorem wrapMaps : Maps (fun (t : T) n => wrap n t) := by
  apply natRec (f:=fun _ _ a => lam a) arg (Maps.lam (Maps.lam arg.right.binder))
  intros
  rfl

theorem packetMaps : Maps (fun i n => packet n (closedTerm i)) := by
  have t : Maps closedTerm :=
    (subMaps.comp enumerationMaps).use (litTree ident).const.given.const
  simp only [packet,overClosed (termClosed _)]
  exact Maps.lam ((wrapMaps.comp ((litTree _).const.node (t.comp arg.left))).use arg.right.succ)

theorem sourceMaps {f : Nat → Sizes} (h : Maps f) : Maps (fun e => source (f e)) := by
  apply Maps.lam
  have a : Maps (fun p : Nat × Nat => Enumerate.diag p.2) := diagMaps.comp arg.right
  have b := diagMaps.comp a.right
  exact a.left.less (((h.comp arg.left).use b.left).use b.right)
    ((packetMaps.comp a.left).use b.left) (litTree _).const

theorem gateMaps : Maps Budget.gate := by
  have m : Maps Budget.message :=
    (Diagonal.guardCompiler.comp (subMaps.use (litTree (v 1)).const.given.const)).use
      (litNat 2).const
  have p : Maps Budget.program := ((litTree _).const.node m).wraps 5
  exact ((((litTree _).const.node p).node (litTree _).const).node (litTree _).const).binder

theorem dispatchMaps (r) : Maps (fun l => Program.dispatch l r) := by
  have u : Maps (fun l => invoke l (v 3)) :=
    (arg.node (litTree _).const).node (litTree _).const
  have p : Maps (fun l => realize (invoke l (v 3)) (v 5)) :=
    ((((litTree _).const.node u).node (litTree _).const).node (litTree _).const).node
      (litTree _).const
  have q : Maps (fun l => runF (v 5) (v 3) (realize (invoke l (v 3)) (v 5))
      (Commands.pair (runH (v 5) (Program.advance (v 3)) (v 2)) (v 1))) :=
    (((litTree _).const.node p).node (litTree _).const).node (litTree _).const
  exact ((litTree _).const.node (((litTree _).const.node q).node (litTree _).const)).wraps 5

theorem buildMaps (l r) :
    Maps (fun e => Quotient.reader (alphabet (Program.dispatch (invoke l (num e)) r))) := by
  have a : Maps (fun e => invoke l (num e)) :=
    ((litTree _).const.node Diagonal.numeral).node (litTree _).const
  have g := gateMaps.comp ((dispatchMaps r).comp a)
  simp only [← Quotient.templateEq]
  exact (subMaps.comp (litTree _).const).use (Maps.lam (g.comp arg.left))

theorem instantiate {f : Nat → Sizes} (mf : Maps f) :
    ∃ s : Nat → Alphabet, Maps (fun e => Quotient.reader (s e)) ∧
      ∀ e, Quotient.Exact (Special (f e)) (s e) := by
  obtain ⟨l,cl,z⟩ := (sourceMaps mf).given
  obtain ⟨r,cr,w⟩ := (show Maps (fun _ : Nat => ident) from (litTree ident).const).given
  let p e := invoke l (num e)
  let a e := Program.dispatch (p e) r
  refine ⟨fun e => alphabet (a e),buildMaps l r,fun e => ?_⟩
  have left (i) : Path 0 (invoke (p e) (num i)) (tree (source (f e) i)) :=
    z e _ Path.nil i _ Path.nil
  have right (i) : Path 0 (invoke r (num i)) (tree ident) := w i _ Path.nil
  have c : Closed (p e) := ⟨⟨cl,numClosed _⟩,DeedProbe.safeI.1⟩
  have h := Quotient.explicitRules c cr left (b:=fun _ => ident) right
  apply Quotient.starFrom (.inl rfl) (validSource (f e)) (fun _ l => covers l)
  have agree (i u) : Program.run (source (f e) i) u = source (f e) i :=
    fixed (specialClosed (validSource ..)) _
  simp only [agree,show ∀ u, Program.run ident u = ident from fun _ => rfl] at h ⊢
  exact h

theorem reduce {f : (Nat × Nat) × Nat → Nat} (mf : Prim f) :
    ∃ x : Nat → T, Maps x ∧ ∀ e, Closed (x e) ∧
      ∀ n c, Markers (n+2) c →
        Point Closed (n+2) c (x e) ∧
        (Point (Retains (n+1) c (x e)) (n+2) c (x e) ↔
          Bounded (fun j k => f ((e,j),k))) := by
  have g : Maps (fun e j k => f ((e,j),k)) := Maps.lam (Maps.lam mf.maps)
  obtain ⟨s,t,h⟩ := instantiate g
  exact ⟨_,t,fun e => ⟨Quotient.readerClosed _,fun _ _ hc => criterion hc (h e)⟩⟩

open Semi

theorem moveRetained {F : T → Script → Replies → Prop} {G : Script → Replies → Prop}
    {x u : T} :
    ((∀ s, (Closed s ∧ s ⬝ u ≈β x) → ∀ i, ∃ r, F s i r) → ∀ j, ∃ t, G j t) ↔
      ∀ j, ∃ s d i t, ∀ r, ((Closed s ∧ joinTest (s ⬝ u) x d = true) → F s i r) → G j t := by
  constructor
  · intro h j
    by_cases a : ∀ s, (Closed s ∧ s ⬝ u ≈β x) → ∀ i, ∃ r, F s i r
    · obtain ⟨t,g⟩ := h a j
      exact ⟨ident,j,j,t,fun _ _ => g⟩
    obtain ⟨s,b⟩ := Classical.not_forall.mp a
    obtain ⟨⟨c,p⟩,q⟩ := Classical.not_imp.mp b
    obtain ⟨d,g⟩ := (joined ..).mp p
    obtain ⟨i,v⟩ := Classical.not_forall.mp q
    exact ⟨s,d,i,(j,j),fun r f => (v ⟨r,f ⟨c,g⟩⟩).elim⟩
  · intro h a j
    obtain ⟨s,d,i,t,g⟩ := h j
    refine ⟨t,?_⟩
    by_cases b : Closed s ∧ joinTest (s ⬝ u) x d = true
    · obtain ⟨r,q⟩ := a s ⟨b.1,(joined ..).mpr ⟨d,b.2⟩⟩ i
      exact g r (fun _ => q)
    · exact g (j,j) (fun d => (b d).elim)

theorem retainedBound (n c x) :
    Point (Retains n c x) (n+1) c x ↔ ∀ p q u w,
      Input (n+1) p → Input (n+1) q → Input (n+1) u → Input (n+1) w →
      ∀ j, ∃ s d i t, ∀ r,
        ((Closed s ∧ joinTest (s ⬝ c n) x d = true) →
          valid (normalized c p ⬝ s) (normalized c q ⬝ s)
            (normalized c u ⬝ s) (normalized c w ⬝ s) i r) →
        valid (wrap (n+1) p ⬝ x) (wrap (n+1) q ⬝ x)
          (wrap (n+1) u ⬝ x) (wrap (n+1) w ⬝ x) j t := by
  simp only [Point,Retains,Solves,← sameIff,validIff]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => moveRetained

end FrontierResearch.Hierarchy.Columns
