import FrontierResearch.Hierarchy.PointAssemble

/-! Label the whole tree by the two programs and the complete vector
of entries at its original dimension. A label at an interior point
accounts for the accumulated branch translations. -/
namespace FrontierResearch.Hierarchy.Binary
open T Budget Program Realizers Rows Trace
local infixl:72 " ⬝ " => T.ap

def trim (n : Nat) : Nat → T → T
  | 0, t => t
  | m+1, t => if n ≤ m then trim n m (see 2 t) else t

theorem trimEq (n t) : trim n n t = t := by
  cases n with
  | zero => rfl
  | succ n => rw [trim,if_neg (by omega)]

theorem trimCongr (n m) {s t} (e : s ≈β t) : trim n m s ≈β trim n m t := by
  induction m generalizing s t with
  | zero => exact e
  | succ m ih =>
    rw [trim,trim]
    split
    · exact ih (e.app (.refl _))
    · exact e

theorem trimEntry {n m} (p : n ≤ m) (t v) :
    trim n (m+1) (tuple t v) ≈β trim n m t := by
  rw [trim,if_pos p]
  exact trimCongr _ _ (seePair 2 t v).conv

inductive Shade (c : Controller) (n : Nat) (l r : T) : Data → T → Prop where
  | leaf {m a b f u} : n ≤ m → a ≈β l → b ≈β r →
      (∀ h, trim n m (f (clip m h)) ≈β u h) → Shade c n l r u (Y c m a b f)
  | fork {m f u} : (∀ g, Below m g → Shade c n l r (transpose u (add g (bit m))) (f g)) →
      Shade c n l r u (Q c m f)
  | top {t u} : Shade c n l r (transpose u (bit 0)) t → Shade c n l r u (tag 0 ⬝ t)

variable {c : Controller} {n m : Nat} {l r a b : T} {u f : Data}

theorem Shade.initial (c n a b f) : Shade c n a b (fun h => f (clip n h)) (Y c n a b f) :=
  .leaf (Nat.le_refl _) (.refl _) (.refl _) (fun h => by rw [trimEq]; exact .refl _)

theorem clipShort {n m} (e : n ≤ m) (g) : clip n (clip m g) = clip n g := by
  funext i
  by_cases h : i < n
  · simp [clip,h,Nat.lt_of_lt_of_le h e]
  · simp [clip,h]

theorem Shade.grow (p : n ≤ m) (x : a ≈β l) (y : b ≈β r)
    (k : ∀ h, trim n m (f (clip m h)) ≈β u h) :
    Shade c n l r u (advance c m a b f) := by
  apply Shade.fork
  intro g q
  apply Shade.leaf (Nat.le.step p) x y
  intro h
  apply (trimEntry p _ _).trans
  have d := k (add h (add g (bit m)))
  rw [clippedAdd,clippedAdd,q.clipped,clipBit,add_zero] at d
  rw [clipShort (Nat.le_succ _)]
  exact d

theorem Shade.shift (k : ∀ g, Below m g →
    Shade c n l r (transpose u (add g (bit m))) (f g)) :
    Shade c n l r u (expand c m f) := by
  cases m with
  | zero =>
    apply Shade.top
    simpa only [zero_add] using k _ (zeroBelow _)
  | succ m =>
    rw [expand]
    apply Shade.fork
    intro g p
    apply Shade.fork
    intro h q
    rw [transposeTwice,exchange h]
    exact k _ (q.added p.flip)

end FrontierResearch.Hierarchy.Binary
