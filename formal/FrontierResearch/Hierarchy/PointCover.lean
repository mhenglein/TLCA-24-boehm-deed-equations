import FrontierResearch.Hierarchy.PointDisplay

/-! Partial calls of the guarded program. An application at
the extra leading binder discards its argument. -/
namespace FrontierResearch.Hierarchy.Diagonal
open T Trace
local infixl:72 " ⬝ " => T.ap

def three (p q r) := lam (token (wk p) (wk q) (wk r) (v 0))
def two (p q) := lam (three (wk p) (wk q) (v 0))
def oneArg (p) := lam (two (wk p) (v 0))
def subject := lam (oneArg (v 0))
def ignore := lam subject

theorem subThree (σ p q r) : sub σ (three p q r) = three (sub σ p) (sub σ q) (sub σ r) := by
  rw [three,sub,subToken,throughWk,throughWk,throughWk]
  rfl

theorem subTwo (σ p q) : sub σ (two p q) = two (sub σ p) (sub σ q) := by
  rw [two,sub,subThree,throughWk,throughWk]
  rfl

theorem subOneArg (σ p) : sub σ (oneArg p) = oneArg (sub σ p) := by
  rw [oneArg,sub,subTwo,throughWk]
  rfl

theorem cSubject : Closed subject := by
  have h := Commands.substituted (n:=0) (σ:=fun _ => ident)
    (fun _ => DeedProbe.safeI.1) subject
  rw [subject,sub,subOneArg] at h
  exact h

theorem cIgnore : Closed ignore := Plotkin.bigger cSubject 1

theorem runIgnore (x) : ignore ⬝ x ≈β subject := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [fixed cSubject]
  exact .refl _

theorem runSubject (p) : subject ⬝ p ≈β oneArg p := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subOneArg]
  exact .refl _

theorem runOne (p q) : oneArg p ⬝ q ≈β two p q := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subTwo,dropWk]
  exact .refl _

theorem runTwo (p q r) : two p q ⬝ r ≈β three p q r := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subThree,dropWk,dropWk]
  exact .refl _

theorem runThree (p q r t) : three p q r ⬝ t ≈β token p q r t := by
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  rw [subToken,dropWk,dropWk,dropWk]
  exact .refl _

theorem compute (p q r t) : subject ⬝ p ⬝ q ⬝ r ⬝ t ≈β token p q r t :=
  (((((runSubject p).app (.refl q)).trans (runOne p q)).app (.refl r)).trans
    (runTwo p q r) |>.app (.refl t)).trans (runThree p q r t)

inductive Live : T → Prop
  | atom {p} : Fits p → Head p → Live p
  | start : Live ignore
  | base : Live subject
  | one {p} : Fits p → Live (oneArg p)
  | two {p q} : Fits p → Fits q → Live (two p q)
  | three {p q r} : Fits p → Fits q → Fits r → Live (three p q r)

variable {p q r : T}

theorem nameFits (i) : Fits (v i) := ⟨_,.name i⟩

theorem fitThree (a : Fits p) (b : Fits q) (c : Fits r) : Fits (three p q r) :=
  (a.shift.node b.shift c.shift (nameFits 0)).abs

theorem fitTwo (a : Fits p) (b : Fits q) : Fits (two p q) :=
  (fitThree a.shift b.shift (nameFits 0)).abs

theorem fitOne (a : Fits p) : Fits (oneArg p) :=
  (fitTwo a.shift (nameFits 0)).abs

theorem Live.fits (a : Live p) : Fits p := by
  cases a with
  | atom f _ => exact f
  | start => exact (fitOne (nameFits 0)).abs.abs
  | base => exact (fitOne (nameFits 0)).abs
  | one f => exact fitOne f
  | two f g => exact fitTwo f g
  | three f g h => exact fitThree f g h

theorem Live.apply (a : Live p) (b : Fits q) : ∃ t, Live t ∧ p ⬝ q ≈β t := by
  cases a with
  | atom f j => exact ⟨_,.atom (f.apply b j) (by simp [Head]),.refl _⟩
  | start => exact ⟨_,.base,runIgnore _⟩
  | base => exact ⟨_,.one b,runSubject _⟩
  | one f => exact ⟨_,.two f b,runOne ..⟩
  | two f g => exact ⟨_,.three f g b,runTwo ..⟩
  | three f g h => exact ⟨_,.atom (f.node g h b) (by simp [Head,token]),runThree ..⟩

end FrontierResearch.Hierarchy.Diagonal
