import FrontierResearch.Semidecision.Mark
import FrontierResearch.Semidecision.Diagonal
import FrontierResearch.Translator

/-! Compile a marked open assignment to a closed program. The syntactic
construction is uniform in the code of the potential recognizer run. -/
namespace FrontierResearch.Semi
open T Program Realizers Commands Probe Diagram Rows Diagonal DeedProbe Information Observe
open Embedding (image)
local infixl:72 " ⬝ " => T.ap

theorem weaken {f : T → T} (h : Maps f) : Maps (fun x => ren Nat.succ (f x)) :=
  (renMaps.comp h).use (Maps.lam arg.right.succ)

theorem compileTable {a : T → Env} (h : ∀ i, Maps (fun x => a x i)) (m : Nat) :
    Maps (fun x => table m (a x)) := by
  have feedMap (k : Nat) {f : T → T} (b : Maps f) :
      Maps (fun x => feed k (f x) (fun i => ren Nat.succ (a x i))) := by
    induction k generalizing f with
    | zero => exact b
    | succ k ih => exact ih (b.node (weaken (h k)))
  exact (feedMap m (litTree _).const).binder

/-- Compile any computably constructed row of n-open terms.
Only closed inputs to the constructor need satisfy the scope condition. -/
theorem compile {m c n} (hc : Markers m c) {a : T → Env}
    (h : ∀ i, Maps (fun x => a x i)) (sc : ∀ x, Closed x → ∀ i, Scope n (a x i)) :
    ∃ f : T → T, Maps f ∧ ∀ x, Closed x → Closed (f x) ∧
      ∀ p q, CleanBody m p → CleanBody m q →
        (Solves (normalized c p) (normalized c q) (f x) ↔ sub (a x) p ≈β sub (a x) q) := by
  obtain ⟨u,hu,inj,act⟩ := Embedding.embedding n
  obtain ⟨d,hd,r⟩ := decoder hc
  let entries (x : T) : Env := fun i => image u n (a x i)
  have e : Maps (fun x => table m (entries x)) :=
    compileTable (a:=entries) (fun i => (litTree u).const.node ((h i).wraps n)) m
  refine ⟨fun x => via d (table m (entries x)),
    ((weaken e).node (litTree _).const).binder,?_⟩
  intro x hx
  have l := sc x hx
  refine ⟨viaScope hd (tableScope fun i _ => ⟨hu,(scopeWrap n 0 _).mpr (l i)⟩),?_⟩
  intro p q b j
  exact (codes hc b.1 j.1 _).symm.trans ((encoded b.1 j.1 (viaReads r (entries x))).trans
    ((changeSides (act _ l _ b.1.2 b.2) (act _ l _ j.1.2 j.2)).trans
      (inj _ _ (substituted l p) (substituted l q))))

def head (z : T) := z ⬝ constI

theorem erase {z} (e : z ≈β ident) (t) : head z ⬝ t ≈β ident :=
  (((e.app (.refl _)).trans (Rows.identity _)).app (.refl _)).trans
    (Par.beta (idle _) (idle _)).conv

theorem program {n c x} (hc : Markers (n+1) c) (hx : Closed x) :
    ∃ f : T → T, Maps f ∧ ∀ z, Closed z → Closed (f z) ∧
      ∀ p q, CleanBody (n+1) p → CleanBody (n+1) q →
        (Solves (normalized c p) (normalized c q) (f z) ↔
          sub (paint (head z)) (sub (row n x) p) ≈β
          sub (paint (head z)) (sub (row n x) q)) := by
  let a (z : T) : Env := fun i => sub (paint (head z)) (residuals n x i)
  have m (i) : Maps (fun z => a z i) :=
    (subMaps.comp (litTree _).const).use (Maps.lam
      ((arg.left.node (litTree _).const).node arg.right.var))
  have sc (z) (hz : Closed z) (i) : Scope n (a z i) := by
    have cl : Closed (head z) := ⟨hz,by simp [constI,ident]⟩
    exact scopeSub (residualScope hx n i) fun _ hi => ⟨Plotkin.bigger cl _,hi⟩
  obtain ⟨f,b,h⟩ := compile (a:=a) hc m sc
  refine ⟨f,b,fun z hz => ⟨(h _ hz).1,?_⟩⟩
  intro p q y j
  have eq {t} (s : CleanBody (n+1) t) :
      sub (paint (head z)) (sub (row n x) t) = sub (a z) t := by
    rw [← padSame s.1.1 (row n x),subSub]
    rfl
  rw [eq y,eq j]
  exact (h _ hz).2 p q y j

end FrontierResearch.Semi
