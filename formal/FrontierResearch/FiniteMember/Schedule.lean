import FrontierResearch.FiniteMember.Paint

/-! A finite, closed program generates the modified stream. The index
enumerates every clean neutral application. Variables never occur as
whole samples. The right side always carries the unmarked packet. -/
namespace FrontierResearch.FiniteMember
open T Budget Trace Commands Diagram Program Realizers
local infixl:72 " ⬝ " => T.ap

def asApp : T → T
  | ap f x => ap f x
  | _ => v 0 ⬝ v 0

def sample (i) := asApp (listing.body i)

theorem goodSample (i) : Compound (sample i) := by
  have g := listing.good i
  unfold sample
  cases e : listing.body i with
  | ap f x => rw [e] at g; exact ⟨g.1,g.2,_,_,rfl⟩
  | v | lam => exact ⟨by simp [asApp,Neutral,Head],by simp [asApp],_,_,rfl⟩

theorem covers {p} (h : Compound p) : ∃ i, sample i = p := by
  obtain ⟨i,e⟩ := listing.covers _ h.1 h.2.1
  obtain ⟨f,x,rfl⟩ := h.2.2
  exact ⟨i,by rw [sample,e]; rfl⟩

def historyAt (s : Alphabet) (n j : Nat) (σ : Env) : Env :=
  fun i => (canvas s 0 (inputs n j σ) (sample i) 0).2

def resultAt (n : Nat) (σ : Env) : Env :=
  fun i => Commands.atom (packet n 0 (sub σ (sample i)))

def script (n j : Nat) (σ : Env) : Env :=
  fun i => (paint slotHead (num 0) (inputs n j σ) (sample i) 0).2

theorem sampleMaps : Maps sample := by
  have f : Maps asApp := by
    apply inspectTree (g:=fun _ => v 0 ⬝ v 0) (f:=fun a b => a.1 ⬝ b.1)
      (h:=fun _ => v 0 ⬝ v 0)
    · exact (litTree _).const
    · exact Maps.lam (arg.left.left.node arg.right.left)
    · exact (litTree _).const
    all_goals intros; rfl
  exact f.comp listingMaps

theorem flagMaps (j : Nat) : Maps (fun i => tag (flag j i)) := by
  have e : (fun i => tag (flag j i)) =
      fun i => if same i j = 0 then tag 1 else tag 0 := by
    funext i
    unfold flag same
    split <;> split <;> simp_all <;> omega
  rw [e]
  exact ((sameMaps.comp arg).use (litNat j).const).cond (litTree _).const (litTree _).const

theorem leftMaps {σ : Env} (h : Maps σ) (n j) : Maps (script n j σ) :=
  ((paintMaps ((flagMaps j).node (h.wraps n)) |>.comp sampleMaps).use (litNat 0).const).right

theorem rightMaps {σ : Env} (h : Maps σ) (n) : Maps (resultAt n σ) :=
  (litTree (tag 0)).const.node ((litTree (tag 0)).const.node
    (((subMaps.comp sampleMaps).use h.given.const).wraps n))

theorem produced {n σ} (cl : ∀ i, Scope n (σ i)) (t j i) :
    run (script n j σ i) (gate t) = historyAt (alphabet t) n j σ i :=
  congrArg Prod.snd (instantiate t (closedInputs cl j) (sample i) 0)

theorem unchanged {n σ} (cl : ∀ i, Scope n (σ i)) (t i) :
    run (resultAt n σ i) (gate t) = resultAt n σ i :=
  fixed (show Closed (resultAt n σ i) from
    ⟨tagClosed _,packetClosed (substituted cl _) _⟩) _

def Scheduled (s : Alphabet) (n j : Nat) (σ : Env) :=
  Rules s (historyAt s n j σ) (resultAt n σ)

/-- Use the already checked gate and dispatcher with two new generators. -/
theorem schedule {n σ} (cl : ∀ i, Scope n (σ i)) (j) (h : Maps σ) :
    ∃ s, Scheduled s n j σ := by
  obtain ⟨l,hl,left⟩ := (leftMaps h n j).given
  obtain ⟨r,hr,right⟩ := (rightMaps h n).given
  let t := Program.dispatch l r
  refine ⟨alphabet t,?_⟩
  constructor
  · intro i x z
    apply joinFree (dispatchPath hl hr 1 (num i) x z)
    dsimp only [Program.branch]
    rw [advanceEq]
    apply joinFree (Program.select 1 _ _ _ (by decide))
    have e := materialize (p:=script n j σ i) (left i _ Path.nil) (gate t)
    rw [produced cl] at e
    exact callPath e .nil
  · intro i
    apply joinFree (dispatchPath hl hr 2 (num i) ident ident)
    dsimp only [Program.branch]
    rw [advanceEq]
    apply joinFree (Program.select 2 _ _ _ (by decide))
    have e := materialize (p:=resultAt n σ i) (right i _ Path.nil) (gate t)
    rw [unchanged cl] at e
    exact ((runHPath _ _ e).arg (tag 2)).app _
  · intro x
    apply joinFree (dispatchPath hl hr 3 (num 0) x ident)
    dsimp only [Program.branch]
    rw [makeWEq]
    exact select 3 _ _ _ (by decide)

end FrontierResearch.FiniteMember
