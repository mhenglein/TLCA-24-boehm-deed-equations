import FrontierResearch.Hierarchy.PointLift
import FrontierResearch.Budget

/-! Substituting the neutral term x x for z creates neither a redex
nor a new way to authorize an existing contraction at zero cost. -/
namespace FrontierResearch.Hierarchy.Diagonal
open T Budget Interpolate
local infixl:72 " ⬝ " => T.ap

def pack (n : Nat) := put (n+1) (v n ⬝ v n)

variable {n i : Nat} {p q : T} {w : Bool}

theorem under (n) : ext (pack n) = pack (n+1) := by
  rw [pack,putExt]
  rfl

theorem varImage (h : sub (pack n) p = v i) : p = v i := by
  cases p with
  | v j => simp only [sub,pack,put] at h; split at h <;> first | contradiction | assumption
  | ap | lam => contradiction

theorem absImage (h : sub (pack n) p = lam q) :
    ∃ b, p = lam b ∧ sub (pack (n+1)) b = q := by
  cases p with
  | v j => simp only [sub,pack,put] at h; split at h <;> contradiction
  | ap => contradiction
  | lam b => rw [sub,under] at h; exact ⟨_,rfl,lam.inj h⟩

theorem small (h : Simple (sub (pack n) p)) : Simple p := by
  generalize e : sub (pack n) p = t at h
  cases h with
  | many =>
    obtain ⟨_,rfl,h⟩ := absImage e
    obtain ⟨_,rfl,_⟩ := absImage h
    exact .many
  | unit =>
    obtain ⟨_,rfl,h⟩ := absImage e
    rw [varImage h]
    exact .unit
  | send =>
    obtain ⟨b,rfl,h⟩ := absImage e
    cases b with
    | lam => contradiction
    | v j => simp [pack,put] at h; split at h <;> simp at h
    | ap f a =>
      rw [varImage (ap.inj h).1]
      exact .send

theorem allowed {a} (h : Allowed w (sub (pack n) p) (sub (pack n) a)) :
    Allowed w p a := h.imp_right (fun j => j.imp small small)

theorem liftStep (h : Step w (sub (pack n) p) q) :
    ∃ r, Step w p r ∧ sub (pack n) r = q := by
  induction p generalizing n q with
  | v i =>
    have a : Normal (sub (pack n) (v i)) := by
      simp only [sub,pack,put]
      split <;> simp [Head]
    exact ⟨_,.var _,(still a h.par).symm⟩
  | lam p ih =>
    rw [sub,under] at h
    cases h with
    | abs b =>
      obtain ⟨_,e,rfl⟩ := ih b
      exact ⟨_,.abs e,by rw [sub,under]⟩
  | ap f a left right =>
    rw [sub] at h
    generalize e : sub (pack n) f = t at h
    cases h with
    | app g b =>
      subst t
      obtain ⟨_,l,rfl⟩ := left g
      obtain ⟨_,r,rfl⟩ := right b
      exact ⟨_,.app l r,rfl⟩
    | beta j g b =>
      have ok := allowed (e.symm ▸ j : Allowed w (sub (pack n) f) (sub (pack n) a))
      obtain ⟨_,rfl,_⟩ := absImage e
      obtain ⟨_,l,h⟩ := left (e.symm ▸ Step.abs g)
      obtain ⟨_,r,rfl⟩ := right b
      cases l with
      | abs s =>
        rw [sub] at h
        rw [← lam.inj h,betaSub]
        exact ⟨_,.beta ok s r,rfl⟩

end FrontierResearch.Hierarchy.Diagonal
