import FrontierResearch.SimpleGeneral.Shape
import FrontierResearch.SimpleGeneral.Transfer

/-! Q008 has a negative answer. The same closed Simple candidate
fails at every common arity above one, for every admissible list. -/
namespace FrontierResearch.SimpleGeneral
open T Trace Rows Plotkin Hierarchy
local infixl:72 " ⬝ " => T.ap

open Candidate
open Universal (Full SingleExpansion)
open Hierarchy.Contexts (Simple simpleIff twoTests)

variable {c : Env} {n : Nat}

/-- The reader exposes exactly four initial lambdas. At the four
fresh names the body is already rigid up to conversion. -/
theorem Reader.exactOrder (d : Reader) : Order 4 d.x := by
  obtain ⟨p,e⟩ := d.order
  have h : Scope 4 p := (scopeWrap ..).mp (e ▸ d.cx : Closed (wrap 4 p))
  have f := full 4 p v
  rw [agree h (s:=fill 4 v v) (q:=v) (fun _ l => slot l _ _),subId,← e] at f
  exact ⟨p,fun _ g => d.rigid _ _ _ _ _ (f.trans g),e ▸ .refl _⟩

/-- Full includes the normal-input conditions and use of every slot.
The two SingleExpansion clauses count 0,0,1,1 redexes, also under the
prefixes. The bodies precede the choice of markers, and the candidate
precedes the arity. Both encodings use the same closed probe. -/
theorem counterexample : ∃ x, Closed x ∧ Order 4 x ∧ Simple x ∧
    ∀ n, ∃ p q u w, Full (n+2) p ∧ Full (n+2) q ∧ Full (n+2) u ∧ Full (n+2) w ∧
      SingleExpansion (n+2) p q u ∧ SingleExpansion (n+2) p q w ∧
      ¬ Solves (wrap (n+2) p) (wrap (n+2) q) x ∧ Solves (wrap (n+2) u) (wrap (n+2) w) x ∧
      ∀ c, Markers (n+2) c → ∀ s, Closed s →
        (Solves (normalized c p) (normalized c q) s ↔
          Solves (normalized c u) (normalized c w) s) ∧
        (Enc (n+2) c p q s ↔ Enc (n+2) c u w s) := by
  obtain ⟨d,h⟩ := cleanDelay
  refine ⟨d.x,d.cx,d.exactOrder,d.simple,fun m =>
    ⟨input d m false false,input d m false true,input d m true false,input d m true true,
      fullInput ..,fullInput ..,fullInput ..,fullInput ..,sideShape h ..,sideShape h ..,
      (originalSplit d m).1,(originalSplit d m).2,?_⟩⟩
  intro c hc s cs
  have g := encodedSame d hc s cs
  exact ⟨g,(Diagram.codes hc (valid ..) (valid ..) _).trans
    (g.trans (Diagram.codes hc (valid ..) (valid ..) _).symm)⟩

/-- Strictness for the existing point predicate, also for η-free deeds. -/
theorem insufficient : ∃ x, Closed x ∧ Order 4 x ∧ Simple x ∧
    ∀ n c, Markers (n+2) c →
      ¬ Point Closed (n+2) c x ∧ ¬ Point Information.CleanDeed (n+2) c x := by
  obtain ⟨d⟩ := inhabitedReader
  exact ⟨d.x,d.cx,d.exactOrder,d.simple,fun _ _ hc =>
    ⟨lose d hc,fun f => lose d hc ((deeds hc).mp f)⟩⟩

theorem binary (hc : Markers 2 c) : ∃ x, Closed x ∧ Simple x ∧ ¬ Point Closed 2 c x := by
  obtain ⟨x,h,_,g,l⟩ := insufficient
  exact ⟨x,h,g,(l 0 c hc).1⟩

/-- The old implication is strict, already at arity two. -/
theorem strict (hc : Markers (n+2) c) :
    (∀ x, Closed x → Point Closed (n+2) c x → Simple x) ∧
    ¬ (∀ x, Closed x → Simple x → Point Closed (n+2) c x) := by
  obtain ⟨x,h,_,g,l⟩ := insufficient
  exact ⟨fun _ cx p => (simpleIff cx).mp (twoTests hc cx p),
    fun r => (l n c hc).1 (r x h g)⟩

/-- Both sides of the strict implication are inhabited at order four.
The identity fails Simple. Unary point recovery still holds universally. -/
theorem controls (hc : Markers (n+2) c) :
    (∃ x, Closed x ∧ Order 4 x ∧ Simple x ∧ Point Closed (n+2) c x) ∧
    (Closed ident ∧ ¬ Simple ident) ∧
    (∀ c, Markers 1 c → ∀ x, Closed x → Point Closed 1 c x) := by
  have h : Shell (wrap 4 loop) := ⟨4,loop,(tagClosed 0).1,.inl rigidLoop,rfl⟩
  have g := constantReturns hc h
  exact ⟨⟨_,h.closed,⟨loop,rigidLoop,.refl _⟩,(strict hc).1 _ h.closed g,g⟩,
    ⟨DeedProbe.safeI.1,fun l => Contexts.control.2 ((simpleIff DeedProbe.safeI.1).mpr l)⟩,
    fun _ c _ h => Candidate.unary c h⟩

/-- If some list of closed βη-normal arguments brings a candidate
to I, one passive comparison witnesses failure of Simple. -/
theorem resetFails {x : T} {xs : List T} (ok : ∀ t ∈ xs, Probe.Safe t)
    (e : Probe.stack x xs ≈β ident) : ¬ Simple x := by
  have evalStack (σ : Env) :
      sub σ (Probe.stack (v 2) xs) = Probe.stack (σ 2) xs := by
    have same : xs.map (sub σ) = xs := by
      calc
        _ = xs.map id := List.map_congr_left fun _ hx => fixed (ok _ hx).1 _
        _ = xs := List.map_id _
    rw [Probe.stackMap,same,sub]
  have base := (Probe.cleanStack (m:=3) (t:=v 2)
    (by simp [Diagram.CleanBody,Input,Neutral,Head]) xs ok).1
  have test : Contexts.Passive 3 1 (Probe.stack (v 2) xs ⬝ v 1 ⬝ ident) := by
    have nf := base.2
    refine ⟨⟨⟨base.1,by simp⟩,bigger DeedProbe.safeI.1 _⟩,
      ⟨headAp _ _,⟨nf.1,nf.2,trivial⟩,trivial⟩,?_⟩
    simp only [sub,evalStack]
    exact ⟨headAp _ _,⟨nf.1,nf.2,trivial⟩,trivial⟩
  have rhs : Contexts.Passive 3 1 (v 0) := by simp [Contexts.Passive,Interpolate.put]
  have step : Probe.stack x xs ⬝ eta (v 0) ⬝ ident ≈β v 0 ⬝ ident :=
    (((e.app (.refl _)).trans (Budget.identity _).conv).app (.refl _)).trans (beta ..)
  intro h
  have j := h _ _ test rhs
  simp only [Contexts.eval,sub,evalStack] at j
  exact Reuse.appVar (rigidVar _) (step.symm.trans (j step))

/-- Even the arguments under a head variable may diverge. -/
theorem noHeadForm {x} (h : Simple x) : ¬ HasHead x := by
  intro a
  obtain ⟨_,ok,e⟩ := finiteReset (ts:=[x]) (by simpa using a)
  exact resetFails ok (e x (by simp)) h

theorem noNormalForm {x} (c : Closed x) (h : Simple x) : ¬ Sharp.HasNF x := by
  rintro ⟨u,e,n⟩
  have stable {t i} (p : Run i u t) : t = u := by
    clear e
    induction p with
    | nil => rfl
    | step f _ ih => cases still n f; exact ih n
  obtain ⟨_,_,_,l,r⟩ := e
  have cu := Interpolate.runScope c l
  rw [stable r] at cu
  obtain ⟨d,i,ys,b,f⟩ := headOfNormal cu n
  exact noHeadForm h ⟨d,i,ys,b,l.conv.trans (r.conv.symm.trans f)⟩

theorem noDeed {x} (d : Deed x) : ¬ Simple x := by
  obtain ⟨cx,b,rfl,_,n⟩ := d
  exact fun h => noNormalForm cx h ⟨_,.refl _,n⟩

end FrontierResearch.SimpleGeneral
