import FrontierResearch.Discriminate
import FrontierResearch.Sharp
/-!
A template has two kinds of free names. A local name will be opened
with a passive probe. An active name can head an application only if
its first argument still mentions a local name.
-/
namespace FrontierResearch.Observe
open T Plotkin Trace Universal
local infixl:72 " ⬝ " => T.ap

def Local (d : Nat) (t : T) := ∃ i, i < d ∧ Occurs i t

def Shape (d : Nat) : T → Prop
  | v _ => True
  | lam p => Shape (d+1) p
  | ap f a => Shape d f ∧ Shape d a ∧ (∀ i, f = v i → d ≤ i → Local d a)

def Pattern (n d : Nat) (t : T) :=
  Scope (d+n) t ∧ Normal t ∧ EtaFree t ∧ Shape d t

theorem occBound {i t n} (h : Scope n t) (e : Occurs i t) : i < n := by
  induction t generalizing i n with
  | v => exact (show i = _ from e).symm ▸ h
  | ap _ _ f a => exact Or.elim e (f h.1) (a h.2)
  | lam _ ih => exact Nat.lt_of_succ_lt_succ (ih h e)

def Paint (n d : Nat) (r : Nat → Nat) :=
  (∀ i, i < d → n ≤ r i ∧ r i < n+2) ∧ ∀ i, r (i+d) = i

theorem Paint.bound {n d r} (c : Paint n d r) {i} (e : i < d+n) : r i < n+2 := by
  by_cases u : i < d
  · exact (c.1 i u).2
  have b := c.2 (i-d)
  rw [Nat.sub_add_cancel (by omega)] at b
  omega

theorem Paint.more {n d r j} (c : Paint n d r) (a : n ≤ j) (b : j < n+2) :
    Paint n (d+1) (fun i => unbind j (up r i)) := by
  constructor
  · intro i hi
    cases i with
    | zero => exact ⟨a,b⟩
    | succ i => exact c.1 i (by omega)
  · exact fun i => c.2 i

theorem opened (e : Env) (b : T) (j) :
    sub e (lam b) ⬝ e j ≈β sub e (ren (unbind j) b) := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subSub,subRen]
  have h : (fun i => sub (one (e j)) (ext e i)) = (fun i => e (unbind j i)) := by
    funext i
    cases i <;> simp [one,ext,unbind,subRen]
  rw [h]
  exact .refl _

/-- Only calls on smaller, non-ground syntax are required. The separate
bare-name test is on a passive atom, so does not require this induction. -/
theorem display {n k d t r} {e : Env} (a : Pattern n d t) (c : Paint n d r)
    (spare : ∀ i, n ≤ i → i < n+2 → e i = passive n k i)
    (bare : ∀ i, i < n+2 → ∀ j, n ≤ j → j < n+2 →
      e i ⬝ passive n k j ≈β passive n k i ⬝ passive n k j)
    (step : ∀ i, i < n → ∀ u, depth u < depth t → Normal u → EtaFree u →
      ¬ Scope n u → Seen n k u (sub e u) →
      e i ⬝ sub e u ≈β passive n k i ⬝ sub e u) :
    Seen n k (ren r t) (sub e (ren r t)) := by
  induction t generalizing d r with
  | v i =>
    have b := c.bound (i:=i) a.1
    exact .atom _ _ b (bare _ b)
  | lam p ih =>
    have b : Pattern n (d+1) p := by
      rw [Pattern,show d+1+n = d+n+1 by omega]
      exact ⟨a.1,a.2.1,a.2.2.1.1,a.2.2.2⟩
    apply Seen.abs
    intro j l u
    rw [renRen]
    apply (ih b (c.more l u) (fun i hi t ht =>
      step i hi t (by simp only [depth]; omega))).change
    have a' := opened e (ren (up r) p) j
    rw [renRen,spare j l u] at a'
    exact a'
  | ap f x left right =>
    rcases a with ⟨⟨sf,sx⟩,⟨_,nf,nx⟩,⟨ef,ex⟩,pf,px,g⟩
    have l := left ⟨sf,nf,ef,pf⟩ c (fun i hi t ht =>
      step i hi t (by simp only [depth]; omega))
    have u := right ⟨sx,nx,ex,px⟩ c (fun i hi t ht =>
      step i hi t (by simp only [depth]; omega))
    refine .app l u (.refl _) ?_
    intro i z
    cases f with
    | lam | ap => contradiction
    | v j =>
      change v (r j) = v i at z
      cases z
      by_cases b : n ≤ r j
      · rw [ren,sub,spare _ b (c.bound sf)]
        exact .refl _
      have dj : d ≤ j := Nat.le_of_not_gt fun h => b (c.1 j h).1
      obtain ⟨y,hy,oy⟩ := g j rfl dj
      exact step _ (by omega) _ (by rw [(boundsRen r x).2.1,depth]; omega)
        (renNormal nx _) (freeRen ex _)
        (fun w => Nat.not_lt_of_ge (c.1 y hy).1 (occBound w (occRen _ oy))) u

theorem ground {n k t} {e : Env} (a : Pattern n 0 t)
    (spare : ∀ i, n ≤ i → i < n+2 → e i = passive n k i)
    (bare : ∀ i, i < n+2 → ∀ j, n ≤ j → j < n+2 →
      e i ⬝ passive n k j ≈β passive n k i ⬝ passive n k j)
    (step : ∀ i, i < n → ∀ u, depth u < depth t → Normal u → EtaFree u →
      ¬ Scope n u → Seen n k u (sub e u) →
      e i ⬝ sub e u ≈β passive n k i ⬝ sub e u) :
    Seen n k t (sub e t) := by
  have c : Paint n 0 id := ⟨by intros; omega,fun _ => rfl⟩
  have x := display a c spare bare step
  rwa [renSame (r:=id) (t:=t) (by intros; rfl)] at x

theorem closedShape {t d} (h : Scope d t) : Shape d t := by
  induction t generalizing d with
  | v => trivial
  | lam _ ih => exact ih h
  | ap _ _ f a =>
    refine ⟨f h.1,a h.2,?_⟩
    rintro i rfl e
    exact (Nat.not_lt_of_ge e h.1).elim

theorem visible {t} (h : Closed t) (a : Normal t) (b : EtaFree t) (k) :
    Seen 0 k t t := by
  have u := ground (k:=k) (n:=0) (e:=passive 0 k) (t:=t)
    ⟨h,a,b,closedShape h⟩ (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => .refl _) (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  rwa [fixed h] at u

theorem finiteBound (m : Nat) (f : Nat → Nat) : ∃ b, ∀ i, i < m → f i ≤ b := by
  induction m with
  | zero => exact ⟨0,by intros; omega⟩
  | succ m ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max b (f m),fun i a => ?_⟩
    by_cases l : i < m
    · exact Nat.le_trans (h i l) (Nat.le_max_left ..)
    · rw [show i=m by omega]; exact Nat.le_max_right ..

/-- Finite discrimination in the form required by the deed tests. -/
theorem decoder {m c} (hc : Markers m c) :
    ∃ d, Closed d ∧ Reads m c d (markers m) := by
  classical
  rcases hc.separation with clean | supplied
  case inr => exact supplied
  obtain ⟨b,h⟩ := finiteBound m (fun i => depth (c i))
  let out (t : T) := if e : ∃ i, i < m ∧ c i = t then markers m (Classical.choose e) else ident
  have closed (t) : Closed (out t) := by
    unfold out
    split
    · rename_i u
      exact selectorClosed (Classical.choose_spec u).1
    · simp [Closed,ident]
  obtain ⟨d,hd,e⟩ := discriminate 0 b b _ (Nat.le_refl _) out closed
  refine ⟨d,hd,?_⟩
  intro i hi
  have si := hc.closed i hi
  have ni := hc.nf i hi
  have ei := clean i hi
  have a := e (c i) (c i) ⟨ni,ei,Nat.le_trans (bounded _).1 (h i hi),h i hi,visible si ni ei _⟩
  have ok : ∃ j, j < m ∧ c j = c i := ⟨i,hi,rfl⟩
  obtain ⟨w,k⟩ := Classical.choose_spec ok
  unfold out at a
  rwa [dif_pos ok,hc.distinct _ _ w hi k] at a

end FrontierResearch.Observe

namespace FrontierResearch

/-- Taking the first m markers in source order discards the low k indices.
A decoder for all slots can output any prescribed table on the retained slots. -/
theorem Markers.take {m k c} (hc : Markers (m+k) c) :
    Markers m (fun i => c (i+k)) := by
  refine ⟨fun i hi => hc.closed _ (by omega),fun i hi => hc.nf _ (by omega),.inr ?_,
    fun i j hi hj e => Nat.add_right_cancel (hc.distinct (i+k) (j+k) (by omega) (by omega) e)⟩
  obtain ⟨d,hd,h⟩ := Observe.decoder hc
  let a : Env := fun i => if k ≤ i then markers m (i-k) else ident
  have cl : ∀ i, i < m+k → Closed (a i) := by
    intro i hi
    unfold a
    split
    · exact selectorClosed (by omega)
    · simp [Closed,ident]
  refine ⟨_,viaScope hd (tableScope cl),?_⟩
  intro i hi
  have z := viaReads h a (i+k) (by omega)
  simpa [a] using z

end FrontierResearch
