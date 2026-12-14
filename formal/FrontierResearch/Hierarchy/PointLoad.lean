import FrontierResearch.Hierarchy.PointSpine

/-! The positive side fixes the two constants carried by the
commands and the trailing block. Self-reference is literal in
the code, including inside tuples and trailing arguments. -/
namespace FrontierResearch.Hierarchy.Slide
open T Trace Layer Plotkin
open OpenLaw (Ctx ticket Op)
local infixl:72 " ⬝ " => T.ap

structure Law where
  n : Nat
  k : Nat
  p : Env
  q : Env
  extra : Stack

def Law.firstSide (b : Law) := feed b.k (v b.n) b.p
def Law.secondSide (b : Law) := run (feed b.k (v b.n) b.q) b.extra
def Law.holds (b : Law) (σ : Env) := sub σ b.firstSide ≈β sub σ b.secondSide
def Law.make (b : Law) : Code :=
  ⟨quoteBody b.n b.k (table b.k b.q), quoteBody b.n b.k (table b.k b.p),
   b.extra.map (quoteBody b.n b.k)⟩
def Law.closedRow (b : Law) := actual b.n b.k (key b.make)
def Law.row (b : Law) (σ : Env) := intended b.n b.k σ

variable {b : Law} {m : Model} {n k d : Nat} {p x : T} {σ τ : Env} {l : Stack}

theorem Law.closed (b : Law) (i : Nat) : Closed (b.closedRow i) := by
  by_cases h : i = b.n
  · simp only [closedRow,actual,if_pos h]; exact cCurry ..
  · simp only [closedRow,actual,if_neg h]; exact tagClosed _

theorem Law.keeps (b : Law) : b.holds b.closedRow := by
  have h : b.closedRow b.n = curry b.k (key b.make) := by simp [closedRow,actual]
  rw [holds,firstSide,secondSide,runSub,subFeed,subFeed,sub,h]
  apply (atCurry ..).trans
  apply Conv.trans _ (runCongr (atCurry ..).symm (.refl _))
  have s : b.extra.map (sub b.closedRow) = block b.make (key b.make) := by
    change _ = (b.extra.map (quoteBody b.n b.k)).map _
    rw [List.map_map]
    rfl
  rw [s]
  apply identify (a:=b.make)
  · change sub b.closedRow (table b.k b.q) ≈β _
    rw [tableSub]; exact .refl _
  · change sub b.closedRow (table b.k b.p) ≈β _
    rw [tableSub]; exact .refl _

def constant (x : T) : Action where
  act d _ := over d x
  inst h _ := subOver h _
  congr _ := .refl _

def shifted (l : Stack) (d : Nat) := l.map (over d)

theorem shiftArgs (g : Above d n σ) (l) :
    (shifted l d).map (sub σ) = shifted l n := by
  simp only [shifted,List.map_map,Function.comp_def,subOver g]

theorem turnAt (o : Exposes b.k (σ b.n)) (y : b.holds (b.row σ)) (d) :
    over d (ticket (σ b.n)) ⬝ over d (sub (b.row σ) (table b.k b.p)) ≈β
    run (over d (ticket (σ b.n)) ⬝ over d (sub (b.row σ) (table b.k b.q)))
      (shifted (b.extra.map (sub (b.row σ))) d) := by
  have j (a) : ticket (σ b.n) ⬝ sub (b.row σ) (table b.k a) ≈β sub (b.row σ) (feed b.k (v b.n) a) := by
    rw [subFeed,sub,show b.row σ b.n = title b.k (σ b.n) by simp [Law.row,intended],tableSub]
    apply (OpenLaw.ticketApp ..).trans
    apply (tableApply ..).trans
    exact feedEq (exposesTitle o).symm (fun _ _ => .refl _)
  rw [Law.holds,Law.firstSide,Law.secondSide,runSub] at y
  have r := (j b.p).trans (y.trans (runCongr (j b.q).symm (.refl _)))
  have z := r.inst (fun i => v (i+d))
  simp only [runSub,sub,← OpenLaw.asSub] at z
  have eq : sub (fun i => v (i+d)) = over d := (funext (OpenLaw.asSub _)).symm
  rwa [eq] at z

end FrontierResearch.Hierarchy.Slide
