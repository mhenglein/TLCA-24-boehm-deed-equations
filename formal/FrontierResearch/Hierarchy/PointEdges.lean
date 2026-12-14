import FrontierResearch.Hierarchy.PointPorts

/-! A finite list of open laws. Each edge has two endpoints and
the same way of returning its common parameter inside a ticket. -/
namespace FrontierResearch.Hierarchy.OpenLaw
open T Trace Rows Merge Plotkin
local infixl:72 " ⬝ " => T.ap

abbrev Edges := List (Op × Op)

def build (a z : T) : Edges → T → T
  | [], t => pair z t
  | (p,q) :: l, t => merge (build a z l (screen p a z))
      (build a z l (screen q a z)) (build a z l t)

def Projects (z : Op) (l : Edges) :=
  ∀ e ∈ l, Retrieves z e.1 ∧ Retrieves z e.2

def Types (l : Edges) := ∀ e ∈ l, Typed e.1 ∧ Typed e.2

def Laws (a : T) (l : Edges) :=
  ∀ e ∈ l, ∀ x, a ⬝ e.1 a x ≈β a ⬝ e.2 a x

variable {z p q : Op} {l : Edges} {a b x y s t u w : T}
  {c : Model} {d : Nat} {e : Ctx}

theorem pairEq (h : pair x y ≈β pair s t) : x ≈β s ∧ y ≈β t :=
  ⟨(firstOf ..).symm.trans ((h.app (.refl _)).trans (firstOf ..)),
   (secondOf ..).symm.trans ((h.app (.refl _)).trans (secondOf ..))⟩

theorem pairCongr (h : x ≈β s) (g : y ≈β t) : pair x y ≈β pair s t :=
  (((Conv.refl _).app (wkCongr h)).app (wkCongr g)).abs

theorem View.pair (r : View c e d false x s) (h : View c e d false y t) :
    View c e d false (Plotkin.pair x y) (Plotkin.pair s t) :=
  .abs (((View.smallApp (View.name (e:=enter e true) (i:=0) id) (r.rise true)).smallApp
    (h.rise true)).gen)

theorem buildSub (σ a z l t) :
    sub σ (build a z l t) = build (sub σ a) (sub σ z) l (sub σ t) := by
  induction l generalizing t with
  | nil => exact subPair ..
  | cons r _ ih =>
    rcases r with ⟨p,q⟩
    simp only [build,subMerge,ih,screenSub]

theorem buildCongr (l : Edges) (h : a ≈β b) (g : s ≈β t) (v : x ≈β y) :
    build a s l x ≈β build b t l y := by
  induction l generalizing x y with
  | nil => exact pairCongr g v
  | cons r _ ih =>
    rcases r with ⟨p,q⟩
    exact fstCongr (ih (screenCongr p h g)) (ih v) (sndCongr (ih (screenCongr q h g)))

theorem View.build (v : Types l) (h : View c e d true a b) (g : View c e d false s t)
    (r : View c e d false x y) :
    View c e d false (OpenLaw.build a s l x) (OpenLaw.build b t l y) := by
  induction l generalizing x y with
  | nil => exact g.pair r
  | cons o _ ih =>
    rcases o with ⟨p,q⟩
    obtain ⟨f,j⟩ := v (p,q) (.head _)
    have u := fun {x y} (r : View c e d false x y) =>
      ih (fun _ m => v _ (.tail _ m)) r
    exact .merger (u (View.screen (f c) h g)) (u (View.screen (j c) h g)) (u r)

def payload (z : Op) (l : Edges) : Op where
  run a t := build a (z a t) l (ticket t)
  subst σ a t := by rw [buildSub,z.subst,ticketSub]
  congr g h := buildCongr _ g (z.congr g h) (ticketCongr h)

theorem typedPayload (g : Typed z) (f : Types l) : Typed (payload z l) :=
  fun c _ _ _ _ _ _ h r => View.build f h (g c h r) r.ticket

theorem retains (h : build a s l x ≈β build a t l y) : s ≈β t := by
  induction l generalizing x y with
  | nil => exact (pairEq h).1
  | cons e _ ih =>
    rcases e with ⟨p,q⟩
    exact ih (refs h).1

theorem hit (d : Projects z l) (h : build a (z a t) l (ticket t) ≈β build a (z a t) l y) :
    ticket t ≈β y ∨ ∃ x, z a t ≈β ticket x := by
  induction l generalizing y with
  | nil => exact .inl (pairEq h).2
  | cons e l ih =>
    rcases e with ⟨p,q⟩
    have pr := d (p,q) (.head _)
    have dh : Projects z l := fun _ m => d _ (.tail _ m)
    rw [build,build,mergeIff] at h
    rcases h with h|⟨h,_⟩|⟨h,_⟩
    · exact ih dh h
    · right
      rcases ih dh h with v|v
      · exact ⟨_,(z.congr (.refl _) (pr.1.image v)).trans (pr.1 _ _)⟩
      · exact v
    · right
      rcases ih dh h with v|v
      · exact ⟨_,(z.congr (.refl _) (pr.2.image v)).trans (pr.2 _ _)⟩
      · exact v

def value (a t) := a ⬝ (t ⬝ ident)
theorem valueTicket (a t) : value a (ticket t) ≈β a ⬝ t := (Conv.refl _).app (ticketId _)

theorem valueScreen (o : Op) (a) (h : s ≈β ticket x) :
    value a (screen o a s) ≈β a ⬝ o a x :=
  (((Conv.refl _).app (((screenCongr _ (.refl _) h).trans
    (screenAt ..)).app (.refl _)))).trans (valueTicket ..)

theorem overTicket (d : Laws a l) (j : s ≈β ticket x)
    (h : build a s l t ≈β build a s l u) : value a t ≈β value a u := by
  induction l generalizing t u with
  | nil => exact (Conv.refl _).app ((pairEq h).2.app (.refl _))
  | cons e l ih =>
    rcases e with ⟨p,q⟩
    have v : value a (screen p a s) ≈β value a (screen q a s) :=
      (valueScreen p a j).trans ((d (p,q) (.head _) x).trans (valueScreen q a j).symm)
    have r : Laws a l := fun _ m => d _ (.tail _ m)
    rw [build,build,mergeIff] at h
    rcases h with h|⟨m,n⟩|⟨m,n⟩
    · exact ih r h
    · exact (ih r m).trans (v.trans (ih r n).symm)
    · exact (ih r m).trans (v.symm.trans (ih r n).symm)

theorem reflects (pr : Projects z l) (d : Laws a l)
    (h : payload z l a t ≈β payload z l a u) : a ⬝ t ≈β a ⬝ u := by
  change build a (z a t) l (ticket t) ≈β build a (z a u) l (ticket u) at h
  have g := h.trans (buildCongr l (.refl _) (retains h).symm (.refl _))
  rcases hit pr g with r|⟨x,r⟩
  · exact (Conv.refl _).app (tickets r)
  · exact (valueTicket a t).symm.trans ((overTicket d r g).trans (valueTicket a u))

theorem connect (m : (p,q) ∈ l) (a s) :
    build a s l (screen p a s) ≈β build a s l (screen q a s) := by
  induction l with
  | nil => cases m
  | cons e l ih =>
    rcases e with ⟨p',q'⟩
    rcases m with _|⟨_,h⟩
    · exact identify ..
    · exact congrData _ _ (ih h)

theorem endpoint (l) (h : Retrieves z p) (a x) :
    payload z l a (p a x) ≈β build a (ticket x) l (screen p a (ticket x)) :=
  buildCongr _ (.refl _) (h ..) (screenAt ..).symm

theorem preserves (pr : Projects z l) :
    Laws (reader (payload z l)) l := by
  rintro ⟨p,q⟩ m x
  obtain ⟨h,g⟩ := pr _ m
  let a := reader (payload z l)
  have u := (endpoint l h a x).trans
    ((connect m a (ticket x)).trans (endpoint l g a x).symm)
  exact (unfoldReader ..).trans (((Conv.refl (tag 1)).app u).trans (unfoldReader ..).symm)

def system (ca : Ground.Lambda a) (pr : Projects z l) (d : Laws a l) : Model :=
  ⟨payload z l,a,ca.1,ca.2,fun _ _ h => reflects pr d h⟩

theorem realize {n m} (hm : Markers (n+1) m) (ca : Ground.Lambda a) (g : Typed z)
    (f : Types l) (pr : Projects z l) (d : Laws a l) :
    ∃ A s, Closed A ∧ Information.CleanDeed s ∧ s ⬝ m n ≈β A ∧
      Laws A l ∧ Reflecting n m a s := by
  let c := system ca pr d
  obtain ⟨s,h,y,_,b⟩ := deed (c:=c) hm (typedPayload g f c)
  exact ⟨_,s,shut _,h,y,preserves pr,b⟩

end FrontierResearch.Hierarchy.OpenLaw
