import FrontierResearch.Hierarchy.PointSubstitution

/-! Project arbitrary joins through readable terms. Extra steps
complete the openings of protected commands. The same argument
also handles ordinary β-contraction at a readable application. -/
namespace FrontierResearch.Hierarchy.OpenLaw
open T Trace Budget Merge
local infixl:72 " ⬝ " => T.ap

variable {c : Model} {d n : Nat} {e : Ctx} {k j w : Bool} {p q r t x y : T}

def Back (c : Model) (e : Ctx) (d : Nat) (k w : Bool) (q x : T) :=
  ∃ r y, Path 0 q r ∧ (w = false → q = r) ∧ View c e d k r y ∧ x ≈β y

theorem inside (a : Path n (lam p) q) : ∃ r, q = lam r ∧ Path n p r := by
  generalize g : lam p = t at a
  induction a generalizing p with
  | nil => exact ⟨_,g.symm,.nil⟩
  | step l _ ih =>
    cases g
    cases l with
    | abs h =>
      obtain ⟨_,y,b⟩ := ih rfl
      exact ⟨_,y,.step h b⟩

theorem contract (l : Path 0 p q) (h : Path 0 r t) :
    Path 0 (sub (one r) p) (sub (one t) q) :=
  joinFree (l.inst _) (h.lift (fun a => sub (one a) q) (fun s => (stay _ _).one s))

theorem backBeta (h : Le k j) (l : Back c e d j w (lam p) x) (r : Back c e d (!j) w q y) :
    Back c e d k w (sub (one q) p) (x ⬝ y) := by
  obtain ⟨_,_,f,i,a,u⟩ := l
  obtain ⟨_,_,g,b,z,t⟩ := r
  obtain ⟨_,rfl,m⟩ := inside f
  cases a with
  | abs v =>
    refine ⟨_,_,contract m g,?_,v.beta z h,(u.app t).trans (Par.beta (idle _) (idle _)).conv⟩
    intro w
    rw [lam.inj (i w),b w]

theorem branch (ok : Realizes c c.op) (a : View c e d false p x) :
    View c e d k (box (c.op (reader c.op) p)) (c.x ⬝ x) :=
  .wrap (ok (View.reader c e d) a) (c.op.congr c.abstracted (.refl _))

theorem View.restore (ok : Realizes c c.op) (a : View c e d k p x) (b : Step w p q) :
    Back c e d k w q x := by
  induction a generalizing q with
  | name l =>
    cases b
    exact ⟨_,_,.nil,fun _ => rfl,.name l,.refl _⟩
  | atom i =>
    rw [tagStill (k:=2+i) b.par]
    exact ⟨_,_,.nil,fun _ => rfl,.atom i,.refl _⟩
  | abs _ ih =>
    cases b with
    | abs u =>
      obtain ⟨_,_,r,g,a,s⟩ := ih u
      exact ⟨_,_,r.abs,fun h => congrArg lam (g h),.abs a,s.abs⟩
  | app h _ _ l r =>
    cases b with
    | app i j =>
      obtain ⟨_,_,p,f,a,u⟩ := l i
      obtain ⟨_,_,q,g,z,s⟩ := r j
      exact ⟨_,_,applyFree p q,fun w => congr (congrArg ap (f w)) (g w),.app h a z,u.app s⟩
    | beta _ i j => exact backBeta h (l (.abs i)) (r j)
  | wrap _ j ih =>
    cases b with
    | app i k =>
      rw [tagStill i.par]
      obtain ⟨_,_,p,f,a,u⟩ := ih k
      exact ⟨_,_,p.arg _,fun w => congrArg box (f w),.wrap a (u.symm.trans j),.refl _⟩
  | link _ _ l r =>
    cases b with
    | app g h =>
      cases g with
      | app i j =>
        rw [tagStill i.par]
        obtain ⟨_,_,p,f,a,u⟩ := l j
        obtain ⟨_,_,q,g,z,s⟩ := r h
        exact ⟨_,_,applyFree (p.arg _) q,fun w => congr (congrArg cell (f w)) (g w),
          .link a z,cellCongr u s⟩
  | main _ ih =>
    cases b with
    | app g h =>
      rw [still (p:=ident) trivial h.par]
      cases g with
      | app j k =>
        rw [still (p:=ident) trivial k.par]
        cases j with
        | app l r =>
          obtain ⟨_,_,p,f,a,u⟩ := ih r
          rcases opened l with rfl|⟨rfl,z⟩
          · exact ⟨_,_,((p.arg _).app _).app _,fun w => congrArg (call c.op) (f w),
              .main a,(Conv.refl _).app u⟩
          · exact ⟨_,_,joinFree ((applyFree z p).app _ |>.app _) (openCall ..),by simp,
              branch ok a,(Conv.refl _).app u⟩
  | snd _ ih =>
    cases b with
    | app g h =>
      rw [still (p:=ident) trivial h.par]
      cases g with
      | app l r =>
        obtain ⟨_,_,p,f,a,u⟩ := ih r
        rcases opened l with rfl|⟨rfl,z⟩
        · exact ⟨_,_,(p.arg _).app _,fun w => congrArg sndCall (f w),.snd a,sndCongr u⟩
        · exact ⟨_,_,joinFree ((applyFree z p).app _) (openG _),by simp,.link a (.snd a),
            (sndCongr u).trans (expandG _)⟩
  | fst _ _ _ left mid right =>
    cases b with
    | app g h =>
      rw [still (p:=ident) trivial h.par]
      cases g with
      | app i j =>
        cases i with
        | app v w =>
          cases v with
          | app l r =>
            obtain ⟨_,_,p,f,a,u⟩ := left r
            obtain ⟨_,_,q,g,z,s⟩ := mid w
            obtain ⟨_,_,b,d,y,t⟩ := right j
            rcases opened l with rfl|⟨rfl,m⟩
            · exact ⟨_,_,(applyFree (applyFree (p.arg _) q) b).app _,by
                intro k; rw [f k,g k,d k],.fst a z y,fstCongr u s t⟩
            · exact ⟨_,_,joinFree ((applyFree (applyFree (applyFree m p) q) b).app _)
                (openF ..),by simp,.fst a a (.link z y),(fstCongr u s t).trans (expandF ..)⟩

theorem View.reflect (ok : Realizes c c.op) (a : View c e d k p x) (b : View c e d j q y)
    (h : p ≈β q) : x ≈β y := by
  let P (x p : T) := ∃ z, View c e d false p z ∧ x ≈β z
  have complete (x) : Completes (P x) := by
    rintro t u ⟨_,g,i⟩ l
    obtain ⟨_,_,p,_,j,f⟩ := g.restore ok (Budget.unrestricted l)
    exact ⟨_,p,_,j,i.trans f⟩
  have keep (x) : Kept (P x) := by
    rintro t u ⟨_,g,i⟩ l
    obtain ⟨_,_,_,r,j,f⟩ := g.restore ok l
    exact ⟨_,(r rfl).symm ▸ j,i.trans f⟩
  obtain ⟨_,⟨_,l,s⟩,⟨_,r,t⟩⟩ :=
    projectEqual (complete x) (complete y) (keep x) (keep y) ⟨_,a.gen,.refl _⟩ ⟨_,b.gen,.refl _⟩ h
  exact s.trans ((l.unique r).trans t.symm)

end FrontierResearch.Hierarchy.OpenLaw
