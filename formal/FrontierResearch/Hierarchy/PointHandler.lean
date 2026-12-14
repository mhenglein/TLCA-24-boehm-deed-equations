import FrontierResearch.Hierarchy.PointArms
import FrontierResearch.Samples

/-! Put a conditional merger behind one normal delay. -/
namespace FrontierResearch.Hierarchy.OneName
open T Plotkin Rows Probe Trace
local infixl:72 " ⬝ " => T.ap

def testBody := Merge.whenEqual (v 4 ⬝ v 2) (v 3 ⬝ v 2) (v 1) (eta (v 1)) (v 0)
def check := wrap 5 testBody
def test (u w : T) := check ⬝ u ⬝ w

theorem closedCheck : Closed check := by
  have c := Commands.substituted (σ:=fun _ => ident) (n:=0)
    (fun _ => DeedProbe.safeI.1) check
  rw [check,subWrap,testBody,Merge.subWhenEqual,subEta] at c
  exact c

theorem closedTest {u w} (a : Closed u) (b : Closed w) : Closed (test u w) :=
  ⟨⟨closedCheck,a⟩,b⟩

theorem checkAt (u w x d t) : test u w ⬝ x ⬝ d ⬝ t ≈β
    Merge.whenEqual (u ⬝ x) (w ⬝ x) d (eta d) t := by
  have e := full 5 testBody (push t (push d (push x (push w (one u)))))
  rw [testBody,Merge.subWhenEqual,subEta] at e
  exact e

def accept (d m) := lam (wk d ⬝ (wk m ⬝ v 0))
def code (b d h) := b ⬝ ignore (DeedProbe.delay h) ⬝ ident ⬝ (b ⬝ ident) ⬝ d
def key (b d) := b ⬝ ignore (ignore d)
def query (b d h) := b ⬝ ignore (accept d (code b d h))

theorem subAccept (σ d m) : sub σ (accept d m) = accept (sub σ d) (sub σ m) := by
  simp only [accept,sub,throughWk]
  rfl

theorem subQuery {h} (c : Closed h) (σ b d) :
    sub σ (query b d h) = query (sub σ b) (sub σ d) h := by
  simp only [query,sub,subIgnore,subAccept,code,fixed (DeedProbe.delaySafe c).1,
    fixed DeedProbe.safeI.1]

theorem takeArg (d m t) : accept d m ⬝ t ≈β d ⬝ (m ⬝ t) := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [sub,dropWk,one]
  exact .refl _

theorem queryAt {b h} (c : Closed h) (j : ReadsOne b) (d t) :
    query b d h ⬝ t ≈β d ⬝ (h ⬝ (b ⬝ ident) ⬝ d ⬝ t) := by
  have run := ((j (DeedProbe.delay h)).app (.refl ident)).trans (DeedProbe.force c)
  exact ((j _).app (.refl t)).trans ((takeArg ..).trans
    ((Conv.refl d).app (((run.app (.refl _)).app (.refl _)).app (.refl _))))

theorem testIff {b d u w} (a : Closed u) (l : Closed w) (r : Rigid d) (j : ReadsOne b) :
    let k := query b d (test u w)
    k ⬝ d ≈β k ⬝ eta d ↔ u ⬝ (b ⬝ ident) ≈β w ⬝ (b ⬝ ident) := by
  intro k
  have run (t) := (queryAt (closedTest a l) j d t).trans
    ((Conv.refl d).app (checkAt ..))
  rw [changeSides (run d) (run (eta d))]
  constructor
  · intro e
    rcases (Merge.condition ..).mp (cancel r r e).2 with g|⟨g,_⟩
    · exact (r _ g).elim
    · exact g
  · intro e
    exact (Conv.refl d).app ((Merge.condition ..).mpr
      (.inr ⟨e,.inl ⟨.refl _,.refl _⟩⟩))

end FrontierResearch.Hierarchy.OneName
