import FrontierResearch.FiniteMember.Schedule

/-! One marked observation, uniform in all clean bodies. No
normalization assumption on the values of the given row. -/
namespace FrontierResearch.FiniteMember
open T Commands Diagram Observe Probe
local infixl:72 " ⬝ " => T.ap

noncomputable def accounting (s : Alphabet) (n : Nat) (σ : Env) : Context :=
  ⟨s,n,fun i => name (sub σ (sample i))⟩

variable {s : Alphabet} {n j : Nat} {σ : Env}

theorem balanced (cl : ∀ i, Scope n (σ i)) :
    ZeroSamples (accounting s n σ) (historyAt s n j σ) (resultAt n σ) := by
  intro d i
  exact ⟨(zeroAtRoot (c:=accounting s n σ) cl j (goodSample i)).2 d,
    .atom (substituted cl _) (.refl _)⟩

/-- A bare variable is already a packet. Every other possible root is
a sampled application, and the right hand packet has mark zero. -/
theorem evaluate (r : Scheduled s n j σ) (cl : ∀ i, Scope n (σ i))
    {p} (h : Neutral p) (e : EtaFree p) :
    sub (assignment s 0 (inputs n j σ)) p ≈β state s (packet n (mark j p) (sub σ p)) := by
  cases p with
  | v => exact .refl _
  | lam => exact (h.1 _ rfl).elim
  | ap f x =>
    have app : Compound (f ⬝ x) := ⟨h,e,_,_,rfl⟩
    have step {p} (g : Compound p) :
        sub (assignment s 0 (inputs n j σ)) p ≈β state s (packet n 0 (sub σ p)) := by
      obtain ⟨i,rfl⟩ := covers g
      apply Conv.trans (exposed (d:=0) (n:=0) r (closedInputs cl j) g.1.2)
      have mode : (canvas s 0 (inputs n j σ) (sample i) 0).1 ≠ 0 :=
        (zeroAtRoot (c:=accounting s n σ) cl j g).1
      rw [shown,if_neg mode]
      have eq := Rules.identify r i
      exact (((Conv.refl _).app eq).app (.refl _)).app (.refl _)
    exact step app

theorem compare (r : Scheduled s n j σ) (cl : ∀ i, Scope n (σ i))
    {p q} (hp : Neutral p) (ep : EtaFree p) (hq : Neutral q) (eq : EtaFree q) :
    let u := assignment s 0 (inputs n j σ)
    sub u p ≈β sub u q ↔ sub σ p ≈β sub σ q ∧ mark j p = mark j q := by
  dsimp only
  rw [changeSides (evaluate r cl hp ep) (evaluate r cl hq eq)]
  constructor
  · exact packetState (c:=accounting s n σ) r (balanced cl) (substituted cl p) (substituted cl q)
  · rintro ⟨a,b⟩
    rw [b]
    exact stateCongr s ((Conv.refl _).app ((wrap_iff ..).mpr a))

/-- For any finite row, a closed row reflects its equality together
with exactly one syntactic predicate. The chosen slot may be arbitrary. -/
theorem markedRow (m : Nat) (a : Env) (j : Nat) :
    ∃ u : Env, (∀ i, Closed (u i)) ∧ ∀ p q, CleanBody m p → CleanBody m q →
      (sub u p ≈β sub u q ↔ sub a p ≈β sub a q ∧ mark j p = mark j q) := by
  obtain ⟨n,cl⟩ := rowBound m a
  obtain ⟨s,r⟩ := schedule cl j (Program.padded m a)
  refine ⟨assignment s 0 (inputs n j (padRow m a)),fun i =>
    stateClosed s (closedInputs cl j i),?_⟩
  intro p q hp hq
  have g := compare r cl hp.1.2 hp.2 hq.1.2 hq.2
  dsimp only at g
  rw [g,padSame hp.1.1,padSame hq.1.1]

theorem markedProbe {n c} (hc : Markers (n+2) c) (j : Nat) :
    ∃ s, Closed s ∧ Refines n c j s := by
  obtain ⟨a,cl,ok⟩ := markedRow (n+2) (row (n+1) ident) j
  obtain ⟨d,hd,read⟩ := decoder hc
  refine ⟨via d (table (n+2) a),viaScope hd (tableScope (fun i _ => cl i)),?_⟩
  intro p q hp hq
  rw [originalRow]
  exact (codes hc hp.1 hq.1 _).symm.trans ((Rows.encoded hp.1 hq.1 (viaReads read a)).trans
    (ok p q hp hq))

end FrontierResearch.FiniteMember
