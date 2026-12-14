import FrontierResearch.Hierarchy.PointPin
import FrontierResearch.Hierarchy.PointInterpolate

/-! Interpolating a use of the open law exposes an argument with
a perturbation invisible at every closed instance. -/
namespace FrontierResearch.Hierarchy.Exposure
open T Rows Plotkin Trace Candidate Layer Coupled Interpolate
local infixl:72 " ⬝ " => T.ap

def funPart (h : T) := Coupled.branch (wk (wk h))
def argPart (p : T) := arg (wk p)

variable {a x h p t u : T}

theorem funEval (h) : funPart h ⬝ ident ≈β argPart (h ⬝ ident) := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,one,dropWk,argPart,arg,wk,ren,fixedRen DeedProbe.safeI.1]
  exact (Conv.refl _).app ((identity _).app (.refl _))

theorem recognize (cx : Closed x) (law : OnAbstractions x) (non : ¬ Broad x) (h p) :
    Accept x (funPart h) (argPart p) ↔ h ⬝ ident ≈β p := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro bad
    apply non
    apply splitAt ⟨h,p,bad⟩ cx
    simpa only [funPart,argPart,overOne,overTwo] using e
  · intro e
    apply law _ _ (etaLam _)
    exact (funEval h).trans ((Conv.refl _).app (e.map wk (fun g => g.rename _)))

theorem funData {n} (ch : Data n h) : Data (n+1) (funPart h) := by
  have s : Scope (n+2) (wk (wk h)) :=
    scopeRen (scopeRen ch.1 (m:=n+1) (fun _ i => Nat.succ_lt_succ i)) (fun _ i => Nat.succ_lt_succ i)
  have d : Normal (wk (wk h)) := renNormal (renNormal ch.2 _) _
  simp [Data,funPart,Coupled.branch,Head,s,d]

theorem argData {n} (cp : Data n p) : Input (n+1) (argPart p) := by
  have s : Scope (n+1) (wk p) := scopeRen cp.1 (fun _ i => Nat.succ_lt_succ i)
  have d : Normal (wk p) := renNormal cp.2 _
  simp [Input,Neutral,argPart,arg,Head,s,d,ident]

theorem subFun (σ h) : sub (ext σ) (funPart h) = funPart (sub σ h) := by
  simp only [funPart,Coupled.branch,sub,throughWk]
  rfl

theorem subArg (σ p) : sub (ext σ) (argPart p) = argPart (sub σ p) := by
  simp only [argPart,arg,sub,throughWk,fixed DeedProbe.safeI.1]
  rfl

def lhs (x h) := query x (wk (funPart h)) (v 0) (v 0)
def rhs (x h) := query x (wk (funPart h)) (v 0) (eta (v 0))

theorem fixedAt (t p) : sub (env 0 t) (wk p) = wk p := by
  rw [subRen]
  have f : (fun i => env 0 t (Nat.succ i)) = (fun i => v (i+1)) := by
    funext i
    simp [env,put]
  rw [f]
  exact (by simpa [wk] using (renSub p Nat.succ v).symm)

theorem applied (cx : Closed x) (law : OnAbstractions x) (non : ¬ Broad x) (h t) :
    sub (env 0 t) (lhs x h) ≈β sub (env 0 t) (rhs x h) ↔ h ⬝ ident ≈β t := by
  have eq : env 0 t 0 = wk (argPart t) := by
    rw [env,put,if_pos rfl,Interpolate.plug,argPart,arg]
    simp only [wk,ren,fixedRen DeedProbe.safeI.1,Nat.zero_add,overTwo]
  simp only [lhs,rhs,query,sub,subEta,fixedAt,fixed cx,eq]
  constructor
  · intro e
    apply (recognize cx law non ..).mp
    simpa only [Accept,query,sub,dropWk,subEta,fixed cx] using e.inst (one ident)
  · intro e
    have j := (recognize cx law non ..).mpr e
    have g := j.inst (fun i => v (i+1))
    have inc (w) : sub (fun i => v (i+1)) w = wk w := by
      simpa [wk] using (renSub w Nat.succ v).symm
    simp only [query,sub,subEta,fixed cx] at g
    simpa only [inc] using g

theorem leftData (ch : Data 1 h) :
    Data 2 (wrap 2 (lhs (v 3) h)) ∧ Data 2 (wrap 2 (rhs (v 3) h)) := by
  have f := funData ch
  have a : Scope 4 (wk (funPart h)) := scopeRen f.1 (by intro; omega)
  have b : Normal (wk (funPart h)) := renNormal f.2 _
  simp [Data,lhs,rhs,query,a,b,Head,eta,wk]

theorem bodyScope (cx : Closed x) (ch : Data 1 h) :
    Scope 3 (lhs x h) ∧ Scope 3 (rhs x h) := by
  have a : Scope 3 (wk (funPart h)) := scopeRen (funData ch).1 (by intro; omega)
  simp [lhs,rhs,query,bigger cx 3,a,eta,wk]

theorem actual (cx : Closed x) (ch : Data 1 h) :
    sub (row 1 x) (wrap 2 (lhs (v 3) h)) = wrap 2 (lhs x h) ∧
    sub (row 1 x) (wrap 2 (rhs (v 3) h)) = wrap 2 (rhs x h) := by
  have e : sub (row 1 x) h = h := by
    apply Eq.trans (agree ch.1 (q:=v) ?_) (subId h)
    intro i hi
    exact tail hi _
  have r : ext (ext (row 1 x)) 3 = x := by simp [ext,first cx,fixedRen cx]
  simp only [wrap,lhs,rhs,query,sub,subEta,r,throughWk,subFun,e]
  exact ⟨rfl,rfl⟩

/-- The first term is normal in a,b. The second has a slot for
a proposed reference, still outside the two local binders. -/
def Visible (x t u) :=
  ∃ a f, Data 2 a ∧ Scope 2 f ∧
    sub (put 1 t) f ≈β sub (row 1 x) a ∧ ¬ sub (put 1 u) f ≈β sub (row 1 x) a

theorem expose (cx : Closed x) (law : OnAbstractions x) (non : ¬ Broad x)
    (ct : Scope 1 t) (diff : ¬ t ≈β u) : Visible x t u := by
  let h := Coupled.delay t
  have dh : Data 1 h := delayed ct
  obtain ⟨cl,cr⟩ := bodyScope cx dh
  have yes := (applied cx law non h t).mpr (force t)
  have no := mt (applied cx law non h u).mp (fun e => diff ((force t).symm.trans e))
  rcases Interpolate.change cl cr yes no with l|r
  · obtain ⟨f,cf,g⟩ := wrapChange l
    exact ⟨_,f,(leftData dh).1,cf,by rw [(actual cx dh).1]; exact g⟩
  · obtain ⟨f,cf,g⟩ := wrapChange r
    exact ⟨_,f,(leftData dh).2,cf,by rw [(actual cx dh).2]; exact g⟩

end FrontierResearch.Hierarchy.Exposure
