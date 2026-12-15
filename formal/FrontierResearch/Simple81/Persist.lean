import FrontierResearch.Simple81.Occurrences

/-! Transport a property which holds throughout the descendants of
some reduct. It need not hold before that reduct is reached. -/
namespace FrontierResearch.Simple81.Length
open T Trace
local infixl:72 " ⬝ " => T.ap

def Persists (P : T → Prop) (p : T) :=
  ∃ n t, Run n p t ∧ ∀ {m u}, Run m t u → P u

variable {x y p q r s t b : T} {a z i j n d : Nat} {P Q : T → Prop}

theorem Persists.ofConv (h : Persists P p) (e : p ≈β q) : Persists P q := by
  obtain ⟨_,_,u,f⟩ := h
  obtain ⟨_,_,_,l,k⟩ := e.symm.trans u.conv
  exact ⟨_,_,l,fun g => f (k.cat g)⟩

theorem Persists.both (h : Persists P p) (j : Persists Q p) :
    Persists (fun t => P t ∧ Q t) p := by
  obtain ⟨_,_,a,f⟩ := h
  obtain ⟨_,_,b,g⟩ := j
  obtain ⟨_,l,k⟩ := grid a b
  exact ⟨_,_,a.cat l,fun u => ⟨f (l.cat u),g (k.cat u)⟩⟩

theorem Persists.map (h : Persists P p) (j : ∀ t, P t → Q t) : Persists Q p := by
  obtain ⟨_,_,a,f⟩ := h
  exact ⟨_,_,a,fun u => j _ (f u)⟩

theorem Persists.rename (h : Persists (atLength i d) p) (ρ : Nat → Nat) :
    Persists (atLength (ρ i) d) (ren ρ p) := by
  have forward {x i k} (f : Nat → Nat) (v : has x i d k) : has (ren f x) (f i) d k := by
    induction x generalizing f k i with
    | v => exact ⟨congrArg f v.1,v.2⟩
    | lam _ ih => exact ih (up f) v
    | ap _ _ l r => exact v.imp (fun a => l _ a) (fun a => r _ a)
  have back {x y n} (f : Nat → Nat) (v : Run n (ren f x) y) :
      ∃ w, Run n x w ∧ y = ren f w := by
    induction n generalizing x with
    | zero => cases v; exact ⟨_,.nil,rfl⟩
    | succ _ ih =>
      cases v with
      | step s j =>
        obtain ⟨_,u,rfl⟩ := unren s
        obtain ⟨_,g,rfl⟩ := ih j
        exact ⟨_,.step u g,rfl⟩
  obtain ⟨_,_,u,h⟩ := h
  refine ⟨_,_,u.map (ren ρ) (fun j => j.rename _),?_⟩
  intro m y j
  obtain ⟨_,s,rfl⟩ := back ρ j
  exact forward ρ (h s)

theorem Copy.toInstance (g : Copy a z t 0 p q) (h : Run n p r) :
    ∃ s, Run n q s ∧ Copy a z t 0 r s := by
  induction h generalizing q with
  | nil => exact ⟨_,.nil,g⟩
  | step h _ ih =>
    obtain ⟨_,u,k⟩ := g.forward h
    obtain ⟨_,j,m⟩ := ih k
    exact ⟨_,.step u j,m⟩

theorem Copy.toSource (g : Copy a z t 0 p q) (h : Run n q s) :
    ∃ r, Run n p r ∧ Copy a z t 0 r s := by
  induction h generalizing p with
  | nil => exact ⟨_,.nil,g⟩
  | step h _ ih =>
    obtain ⟨_,u,k⟩ := g.back h
    obtain ⟨_,j,m⟩ := ih k
    exact ⟨_,.step u j,m⟩

theorem Copy.push (g : Copy a z t 0 p q) (f : ∀ {x y}, Copy a z t 0 x y → P x → Q y)
    (h : Persists P p) : Persists Q q := by
  obtain ⟨_,_,u,h⟩ := h
  obtain ⟨_,j,c⟩ := g.toInstance u
  refine ⟨_,_,j,?_⟩
  intro m w k
  obtain ⟨_,l,e⟩ := c.toSource k
  exact f e (h l)

theorem Copy.pull (g : Copy a z t 0 p q) (f : ∀ {x y}, Copy a z t 0 x y → Q y → P x)
    (h : Persists Q q) : Persists P p := by
  obtain ⟨_,_,u,h⟩ := h
  obtain ⟨_,j,c⟩ := g.toSource u
  refine ⟨_,_,j,?_⟩
  intro m w k
  obtain ⟨_,l,e⟩ := c.toInstance k
  exact f e (h l)

theorem bareAcross (g : Copy a z t 0 p x) (j : Copy i z b 0 p y) (e : x ≈β y)
    (h : Persists (atLength a 0) p) : Persists (atLength i 0) p :=
  have u : Persists (atLength 0 0) x := g.push (fun l => (l.lengthZero 0).mp) h
  j.pull (fun l => (l.lengthZero 0).mpr) (u.ofConv e)

theorem longer (g : Copy a z t 0 p x) (j : Copy i z b 0 p y)
    (e : x ≈β y) (ne : ¬b ≈β t) (h : Persists (atLength z d) p) :
    Persists (atLength i (d+1)) p :=
  have u : Persists (withFirst 0 (d+1) t) x := g.push (fun l => l.grow) h
  j.pull (fun l => l.origin ne) (u.ofConv e)

end FrontierResearch.Simple81.Length
