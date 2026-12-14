import FrontierResearch.Hierarchy.PointTemplate

/-! A normal guard and an observable alteration from any certified
equation separating the diagonal test from the independent one. -/
namespace FrontierResearch.Hierarchy.Contexts
open T Rows Plotkin Trace Candidate Coupled Exposure Interpolate Layer
local infixl:72 " ⬝ " => T.ap

variable {n : Nat} {p q a x h t u : T} {d e : Template}

def probe (d : Template) (a h p) :=
  lam (showAt d (wk a) (v 0) (argPart p) (wk h))

theorem probeValid (d : Template) (ua : Input n a) (dh : Data n h) (dp : Data n p) :
    Data n (probe d a h p) := by
  have y : Input (n+1) (wk a) :=
    ⟨scopeRen ua.1 (fun _ j => Nat.succ_lt_succ j),renHead ua.2.1 _,renNormal ua.2.2 _⟩
  have z : Input (n+1) (v 0) := ⟨Nat.zero_lt_succ _,by simp [Head],trivial⟩
  exact showAtValid d y z (argData dp)
    ⟨scopeRen dh.1 (fun _ j => Nat.succ_lt_succ j),renNormal dh.2 _⟩

theorem probeSub (d : Template) (σ a h p) :
    sub σ (probe d a h p) = probe d (sub σ a) (sub σ h) (sub σ p) := by
  simp only [probe,sub,showAtSub,throughWk,subArg]
  rfl

theorem probeCongr (d : Template) (a p) (e : t ≈β u) : probe d a t p ≈β probe d a u p := by
  apply Conv.abs
  apply subCongr d.safe.1
  apply four
  · exact e.map wk (fun g => g.rename _)
  · exact .refl _
  · exact .refl _
  · exact .refl _

theorem probeIff (ca : Closed a) (d e : Template) (h p) :
    probe d a h p ≈β probe e a h p ↔ Same d e a (funPart h) (argPart p) := by
  unfold probe
  rw [show wk a = a from fixedRen ca _]
  exact (wrap_iff 1 _ _).trans (changeSides (realize ..) (realize ..))

theorem guard (cx : Closed x) (law : Diag d e x) :
    ∃ g j, Data 1 g ∧ Data 1 j ∧ Holds g j x ∧
      ∀ a, Closed a → Holds g j a → a ≈β x ∨ Free d e a := by
  let h := DeedProbe.delay x
  obtain ⟨ch,nh,_⟩ := DeedProbe.delaySafe cx
  have dh : Data 1 h := ⟨bigger ch 1,nh⟩
  have i : Input 1 (v 0) := by simp [Input,Neutral,Head]
  have t : Data 1 (v 0) := ⟨i.1,i.2.2⟩
  have atGuard (a) (ca : Closed a) :
      Holds (probe d (v 0) h (v 0)) (probe e (v 0) h (v 0)) a ↔
      Same d e a (funPart h) (argPart a) := by
    simp only [Holds,Coupled.atName,probeSub,fixed ch,sub,h]
    exact probeIff ca ..
  refine ⟨_,_,probeValid d i dh t,probeValid e i dh t,
    (atGuard x cx).mpr (diagonal cx law h x (DeedProbe.force cx)),?_⟩
  intro a ca s
  by_cases l : a ≈β x
  · exact .inl l
  · exact .inr (separate ca (fun g => l (g.symm.trans (DeedProbe.force cx))) ((atGuard a ca).mp s))

def source (d : Template) (x h) := showAt d x (v 1) (v 0) (wk (wk h))

theorem sourceData (d : Template) (dh : Data 1 h) :
    Data 2 (wrap 2 (source d (v 3) h)) := by
  have a : Scope 3 (wk h) := scopeRen dh.1 (by intro; omega)
  have b : Data 4 (wk (wk h)) :=
    ⟨scopeRen a (fun _ j => Nat.succ_lt_succ j),renNormal (renNormal dh.2 _) _⟩
  exact showAtValid d (by simp [Input,Neutral,Head])
    (by simp [Input,Neutral,Head]) (by simp [Input,Neutral,Head]) b

theorem sourceScope (d : Template) (cx : Closed x) (dh : Data 1 h) : Scope 3 (source d x h) := by
  apply scopeSub d.safe.1
  apply four
  · exact scopeRen (scopeRen dh.1 (m:=2) (fun _ j => Nat.succ_lt_succ j))
      (fun _ j => Nat.succ_lt_succ j)
  · exact Nat.zero_lt_succ _
  · exact Nat.lt_succ_of_lt (Nat.lt_succ_self 1)
  · exact bigger cx 3

theorem actualSource (d : Template) (cx : Closed x) (ch : Data 1 h) :
    sub (row 1 x) (wrap 2 (source d (v 3) h)) = wrap 2 (source d x h) := by
  have e : sub (row 1 x) h = h := by
    apply Eq.trans (agree ch.1 (q:=v) ?_) (subId h)
    intro i hi
    exact tail hi _
  have r : ext (ext (row 1 x)) 3 = x := by simp [ext,first cx,fixedRen cx]
  simp only [wrap,source,sub,showAtSub,r,throughWk,e]
  rfl

theorem wkEval (s : Scope 3 t) (a k p) :
    wk (eval t a k p) = eval t (wk a) (wk k) (wk p) := by
  have inc (w) : sub (fun i => v (i+1)) w = wk w := by
    simpa [wk] using (renSub w Nat.succ v).symm
  simpa only [inc] using evalSub s (fun i => v (i+1)) a k p

theorem instanceOf (d : Template) (cx : Closed x) (h t) :
    sub (env 0 t) (source d x h) ≈β wk (eval d.body x (funPart h) (argPart t)) := by
  have eq : env 0 t 0 = wk (argPart t) := by
    rw [env,put,if_pos rfl,Interpolate.plug,argPart,arg]
    simp only [wk,ren,fixedRen DeedProbe.safeI.1,Nat.zero_add,overTwo]
  have k : call (v 1) (wk (wk h)) = wk (funPart h) := by
    simp only [call,funPart,Coupled.branch,wk,ren,renRen,up]
  rw [source,showAtSub,fixed cx,sub,sub,eq,fixedAt,wkEval d.scope,
    show wk x = x from fixedRen cx _,← k]
  exact realize ..

theorem appliedSource (cx : Closed x) (law : Diag d e x) (non : ¬ Free d e x) (h t) :
    sub (env 0 t) (source d x h) ≈β sub (env 0 t) (source e x h) ↔ h ⬝ ident ≈β t := by
  rw [changeSides (instanceOf d cx ..) (instanceOf e cx ..),← exactTest cx law non]
  exact ⟨fun g => overReflect (n:=1) g,fun g => g.map wk (fun j => j.rename _)⟩

theorem expose (cx : Closed x) (law : Diag d e x) (non : ¬ Free d e x)
    (ct : Scope 1 t) (diff : ¬ t ≈β u) : Visible x t u := by
  let h := Coupled.delay t
  have dh : Data 1 h := delayed ct
  have yes := (appliedSource cx law non h t).mpr (force t)
  have no := mt (appliedSource cx law non h u).mp (fun e => diff ((force t).symm.trans e))
  rcases Interpolate.change (sourceScope d cx dh) (sourceScope e cx dh) yes no with l|r
  · obtain ⟨f,cf,g⟩ := wrapChange l
    exact ⟨_,f,sourceData d dh,cf,by rw [actualSource d cx dh]; exact g⟩
  · obtain ⟨f,cf,g⟩ := wrapChange r
    exact ⟨_,f,sourceData e dh,cf,by rw [actualSource e cx dh]; exact g⟩

end FrontierResearch.Hierarchy.Contexts
