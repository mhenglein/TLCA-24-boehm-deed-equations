import FrontierResearch.Simple81.Pool

/-! A cell specified up to replacing one of its three entries by E.
Its label is symmetric because the three references are unordered. -/
namespace FrontierResearch.Simple81.Tape.Replace
open T Rows Plotkin Orbit Pool
local infixl:72 " ⬝ " => T.ap

def alt (x y) := bag edge x y
def label (a b c t) := pool (alt b c) (alt c a) (alt a b) t
def write (a b c) := label a b c (alt b c)

variable {a b c x y z t u : T}

theorem subAlt (σ x y) : sub σ (alt x y) = alt (sub σ x) (sub σ y) := by
  rw [alt,subBag,fixed closedEdge]; rfl

theorem subLabel (σ a b c t) :
    sub σ (label a b c t) = label (sub σ a) (sub σ b) (sub σ c) (sub σ t) := by
  simp only [label,subPool,subAlt]

theorem subWrite (σ a b c) : sub σ (write a b c) = write (sub σ a) (sub σ b) (sub σ c) := by
  rw [write,subLabel,subAlt]; rfl

theorem altCongr (e : a ≈β x) (f : b ≈β y) : alt a b ≈β alt x y :=
  bagCongr (.refl _) e f

theorem labelCongr (e : a ≈β x) (f : b ≈β y) (g : c ≈β z) (j : t ≈β u) :
    label a b c t ≈β label x y z u :=
  poolCongr (altCongr f g) (altCongr g e) (altCongr e f) j

theorem writeCongr (e : a ≈β x) (f : b ≈β y) (g : c ≈β z) :
    write a b c ≈β write x y z :=
  labelCongr e f g (altCongr f g)

theorem altFlip (a b) : alt a b ≈β alt b a :=
  (cycle ..).trans (Orbit.reverse ..)

theorem writeCycle (a b c) : write a b c ≈β write b c a :=
  (Pool.rotate ..).trans (pooled (.inr (.inr (.refl _))) (.inl (.refl _)))

theorem writeFlip (a b c) : write a b c ≈β write c b a :=
  (Pool.reverse ..).trans
    ((poolCongr (altFlip ..) (altFlip ..) (altFlip ..) (altFlip ..)).trans
      (pooled (.inr (.inr (.refl _))) (.inl (.refl _))))

def logbook : Recorder := ⟨write,subWrite,writeCongr,writeCycle,writeFlip⟩

/-- If the input avoids all three replacements, no comparison with
a label, even at other parameters, can hide the input. -/
theorem reflect (h : ¬Hit (alt b c) (alt c a) (alt a b) t)
    (e : label a b c t ≈β label x y z u) : t ≈β u := recover h e

theorem missing (f : ¬t ≈β edge) (g : ¬u ≈β edge) (k : ¬x ≈β edge) :
    ¬Hit (alt b c) (alt c a) (alt a b) (bag t u x) := by
  have ne (v w) (e : bag t u x ≈β alt v w) : False :=
    (member e.symm).elim (fun p => f p.symm) fun j =>
      j.elim (fun p => g p.symm) (fun p => k p.symm)
  exact fun h => h.elim (ne _ _) fun j => j.elim (ne _ _) (ne _ _)

theorem guard {k} (hk : k ≤ 1) :
    label root (v 0 ⬝ root ⬝ edge) (v 0 ⬝ edge)
      (bag (direct k) (v 0 ⬝ root ⬝ edge) (v 0 ⬝ edge)) ≈β
    write root (v 0 ⬝ root ⬝ edge) (v 0 ⬝ edge) ↔ k = 1 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    have z : k = 0 := by omega
    subst k
    have j := reflect (missing (rigid _) (rigidApp (rigidApp (rigidVar 0) _) _ _)
      (rigidApp (rigidVar 0) _ _)) h
    exact rigid _ (cancelCell j)
  · rintro rfl; exact .refl _

end FrontierResearch.Simple81.Tape.Replace
