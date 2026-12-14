import FrontierResearch.Hierarchy.PointTransfer

/-! A shared continuation returns its parameter inside a fresh
abstraction. A test that hits an endpoint forces genuine membership
in the image even on a malformed, open, or divergent input. -/
namespace FrontierResearch.Hierarchy.OpenLaw
open T Trace Rows Plotkin
local infixl:72 " ⬝ " => T.ap

def ticket (t) := lam (v 0 ⬝ wk t)
def send (o : Op) (a j) := lam (wk j ⬝ o (wk a) (v 0))
def screen (o : Op) (a z) := lam (wk z ⬝ send o (wk a) (v 0))
def parameter (o : Op) (a t) := o a t ⬝ ident
def rebuild (z o : Op) (a) := lam (o (wk a) (parameter z (wk a) (v 0)))
def Retrieves (z o : Op) := ∀ a x, z a (o a x) ≈β ticket x
def Typed (o : Op) := ∀ c, Realizes c o

variable {o z : Op} {a b j k p q x y : T} {c : Model} {e : Ctx} {d : Nat}

theorem ticketSub (σ t) : sub σ (ticket t) = ticket (sub σ t) := by
  simp only [ticket,sub,throughWk]
  rfl

theorem sendSub (σ o a j) : sub σ (send o a j) = send o (sub σ a) (sub σ j) := by
  simp only [send,sub,throughWk,Op.subst]
  rfl

theorem screenSub (σ o a x) : sub σ (screen o a x) = screen o (sub σ a) (sub σ x) := by
  simp only [screen,sub,sendSub,throughWk]
  rfl

theorem wkCongr (a : p ≈β q) : wk p ≈β wk q := a.map wk (fun h => h.rename _)

theorem ticketCongr (h : p ≈β q) : ticket p ≈β ticket q :=
  ((Conv.refl _).app (wkCongr h)).abs

theorem sendCongr (o : Op) (h : a ≈β b) (l : j ≈β k) : send o a j ≈β send o b k :=
  ((wkCongr l).app (o.congr (wkCongr h) (.refl _))).abs

theorem screenCongr (o : Op) (h : a ≈β b) (l : p ≈β q) :
    screen o a p ≈β screen o b q :=
  ((wkCongr l).app (sendCongr o (wkCongr h) (.refl _))).abs

theorem ticketApp (t j) : ticket t ⬝ j ≈β j ⬝ t := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [sub,dropWk]
  exact .refl _

theorem ticketId (t) : ticket t ⬝ ident ≈β t := (ticketApp ..).trans (identity _)

theorem tickets (h : ticket p ≈β ticket q) : p ≈β q :=
  (ticketId p).symm.trans ((h.app (.refl ident)).trans (ticketId q))

theorem sendApp (o : Op) (a j t) : send o a j ⬝ t ≈β j ⬝ o a t := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [sub,dropWk,o.subst,dropWk]
  exact .refl _

theorem screenApp (o a z j) : screen o a z ⬝ j ≈β z ⬝ send o a j := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [sub,dropWk,sendSub,dropWk]
  exact .refl _

theorem opRise (o : Op) (a t) : wk (o a t) = o (wk a) (wk t) := by
  simp only [wk,asSub,o.subst]

theorem screenAt (o : Op) (a x) : screen o a (ticket x) ≈β ticket (o a x) := by
  have h : wk (ticket x) = ticket (wk x) := by simp only [wk,asSub,ticketSub]
  rw [screen,h]
  change _ ≈β lam (v 0 ⬝ wk (o a x))
  rw [opRise]
  exact ((ticketApp ..).trans (sendApp ..)).abs

theorem rebuildApp (z o : Op) (a t) : rebuild z o a ⬝ t ≈β o a (parameter z a t) := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [o.subst,dropWk,parameter,sub,z.subst,dropWk]
  exact .refl _

theorem Retrieves.back (h : Retrieves z o) (a x) :
    parameter z a (o a x) ≈β x :=
  ((h a x).app (.refl _)).trans (ticketId _)

theorem Retrieves.fixed (h : Retrieves z o) (a x) :
    rebuild z o a ⬝ o a x ≈β o a x :=
  (rebuildApp ..).trans (o.congr (.refl _) (h.back ..))

theorem Retrieves.sameSend (h : Retrieves z o) (a) :
    send o a ident ≈β send o a (rebuild z o a) := by
  have u : wk (rebuild z o a) = rebuild z o (wk a) := by
    rw [wk,asSub]
    simp only [rebuild,parameter,Op.subst,sub,throughWk]
    rw [← asSub]; rfl
  rw [send,send,u]
  exact ((identity _).trans (h.fixed _ _).symm).abs

theorem Retrieves.image (h : Retrieves z o)
    (hit : ticket p ≈β screen o a q) : p ≈β o a (parameter z a p) := by
  have eq (j) := (ticketApp p j).symm.trans ((hit.app (.refl j)).trans (screenApp ..))
  exact (identity _).symm.trans ((eq ident).trans
    (((Conv.refl _).app (h.sameSend a)).trans
      ((eq (rebuild z o a)).symm.trans (rebuildApp ..))))

theorem View.ticket (h : View c e d false p x) :
    View c e d false (OpenLaw.ticket p) (OpenLaw.ticket x) :=
  .abs ((View.smallApp (View.name (e:=enter e true) (i:=0) id) (h.rise true)).gen)

theorem View.send (u : Realizes c o) (h : View c e d true a x) (g : View c e d true j k) :
    View c e d true (OpenLaw.send o a j) (OpenLaw.send o x k) :=
  .abs ((g.rise false).smallApp (u (h.rise false) (.name id)))

theorem View.screen (u : Realizes c o) (h : View c e d true a x) (g : View c e d false p y) :
    View c e d false (OpenLaw.screen o a p) (OpenLaw.screen o x y) :=
  .abs ((g.rise true).generalApp (View.send u (h.rise true) (.name id)))

end FrontierResearch.Hierarchy.OpenLaw
