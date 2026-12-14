import FrontierResearch.Hierarchy.PointSelect

/-! Verify the hypothesis of the call split on the assembled
context. The only passive slots of P are k and y. There is no
data restriction on the result of the call k y. -/
namespace FrontierResearch.Hierarchy.Nested
open T Rows Trace Plotkin Contexts Coupled Interpolate
local infixl:72 " ⬝ " => T.ap

def Pattern (p : T) :=
  Scope 4 p ∧ Normal p ∧ Normal (applyP p (v 3) ident ident (v 0))
def request (t p) := lam (display t p (v 4) (v 3) (v 2) (v 1) (v 0))

variable {n i : Nat} {t p a k y r c z h j x : T}

theorem dataOf (u : Input n t) : Data n t := ⟨u.1,u.2.2⟩

theorem dataUp (u : Data n t) : Data (n+1) (wk t) :=
  ⟨scopeRen u.1 (fun _ e => Nat.succ_lt_succ e),renNormal u.2 _⟩

theorem inputUp (u : Input n t) : Input (n+1) (wk t) :=
  ⟨(dataUp (dataOf u)).1,renHead u.2.1 _,renNormal u.2.2 _⟩

theorem plus (u : Input n t) (w : Data n p) : Input n (t ⬝ p) :=
  ⟨⟨u.1,w.1⟩,by simp [Head],u.2.1,u.2.2,w.2⟩

theorem nameIn (e : i < n) : Input n (v i) := ⟨e,by simp [Head],trivial⟩
theorem idData (n) : Data n ident := ⟨bigger DeedProbe.safeI.1 _,trivial⟩

theorem Pattern.safe (b : Pattern p) (a' : Input n a) (k' : Data n k)
    (y' : Data n y) (r' : Input n r) : Data n (applyP p a k y r) := by
  refine ⟨scopeSub b.1 ?_,normalTransfer b.1 b.2.2 ?_⟩
  · exact four r'.1 y'.1 k'.1 a'.1
  · apply four
    · exact ⟨r'.2.2,fun _ => r'.2.1⟩
    · exact ⟨y'.2,fun e => (e _ rfl).elim⟩
    · exact ⟨k'.2,fun e => (e _ rfl).elim⟩
    · exact ⟨a'.2.2,fun _ => a'.2.1⟩

theorem packetOK (uc : Input n c) (uz : Data n z) (ur : Input n r) :
    Input n (packet c z r) :=
  plus (plus (plus uc (dataOf ur)) (dataOf (plus ur (idData _)))) (dataOf (plus ur uz))

theorem tapOK (uc : Input n c) (uz : Data n z) : Data n (tap c z) :=
  dataOf (n:=n+1) (t:=packet (wk c) (wk z) (v 0))
    (packetOK (inputUp uc) (dataUp uz) (nameIn (Nat.zero_lt_succ _)))

theorem displayOK (g : Pattern p) (b : Passive 3 1 t) (ua : Input n a) (uz : Data n z)
    (uh : Input n h) (uj : Input n j) (uc : Input n c) : Data n (display t p a z h j c) := by
  have q := tapOK uc uz
  have v0 := nameIn (Nat.zero_lt_succ n)
  have m : Data n (middle p a c z) := g.safe (inputUp ua) (dataUp q) (dataOf v0)
    (packetOK (inputUp uc) (dataUp uz) v0)
  have l : Data n (left p a c z) := g.safe ua q (idData _)
    (plus (plus (plus uc (idData _)) (idData _)) uz)
  have r : Data n (right p a c z h j) := g.safe ua q uz
    (plus (plus (plus uc uz) (dataOf uj)) (dataOf uh))
  have f : Input n (outlet p a c z h j) := plus (plus (plus uc m) l) r
  refine ⟨scopeSub b.1 (three f.1 q.1 ua.1),b.valid ?_⟩
  exact three ⟨f.2.2,fun _ => f.2.1⟩ ⟨q.2,fun e => (e rfl).elim⟩ ⟨ua.2.2,fun _ => ua.2.1⟩

theorem ready (g : Pattern p) (b : Passive 3 1 t) : Passive 4 2 (request t p) := by
  have f (z) (dz : Data 5 z) := displayOK g b (nameIn (show 4 < 5 by decide)) dz
    (nameIn (show 2 < 5 by decide)) (nameIn (show 1 < 5 by decide)) (nameIn (show 0 < 5 by decide))
  have e := f (v 3) ⟨by simp,trivial⟩
  refine ⟨e.1,e.2,?_⟩
  rw [request,sub,displaySub b.1 g.1]
  exact (f _ (idData 5)).2

theorem atValue (cx : Closed x) (g : Scope 4 p) (h : Scope 3 t) (r) :
    value (request t p) x r =
      lam (display t p x (eta (v 1)) (v 1 ⬝ eta (v 1)) (wk r) (v 0)) := by
  rw [value,applyP,request,sub,displaySub h g]
  change lam (display t p (wk x) _ _ _ _) = _
  rw [wk,fixedRen cx]
  rfl

end FrontierResearch.Hierarchy.Nested
