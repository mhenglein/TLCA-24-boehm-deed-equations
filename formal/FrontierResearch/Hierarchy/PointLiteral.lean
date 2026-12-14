import FrontierResearch.Hierarchy.PointCircuit

/-! One or two closed deed tests for terms failing to generate
a given literal. A loss requires repeated universal generation. -/
namespace FrontierResearch.Hierarchy.Permanent
open T Rows Candidate Interpolate

variable {n : Nat} {p q x u t z w : T} {c : Env}

theorem blocked (a : Omits t p) (b : Closed t) (n) :
    Omits (cycle t) (sub (fan n) p) := by
  obtain ⟨_,_,g,h⟩ := a.blocks b
  refine ⟨_,_,g.inst _,?_⟩
  intro _ _ j r
  obtain ⟨_,l,rfl⟩ := (fanOk n).path j
  exact h l ((fanOk n).reflect (cycleClosed b) (cycleBad t) r)

def Fails (n : Nat) (x t p : T) := Omits t (sub (row n x) p)

theorem pairLiteral (hc : Markers (n+1) c) (cx : Closed x) (ct : Closed t) :
    ∃ z w, Witness n c x z ∧ Witness n c x w ∧
    ∀ p q, Input (n+1) p → Input (n+1) q → (Fails n x t p ∨ Fails n x t q) →
      (Answer n x p q ↔ Bit c z p q ∧ Bit c w p q) := by
  obtain ⟨z,h,g⟩ := witness hc cx frozenLoop.closed
  obtain ⟨w,k,l⟩ := witness hc cx (cycleClosed ct)
  refine ⟨z,w,h,k,?_⟩
  intro p q a b e
  refine ⟨fun j => ⟨sound hc a b g j,sound hc a b l j⟩,?_⟩
  intro j
  apply Classical.byContradiction
  intro d
  apply distinguishes cx a b d
  have r := (answer hc a b g).mp j.1
  have s := (answer hc a b l).mp j.2
  rcases e with y | y
  · exact withLoop (recurrent ct) (blocked y ct n) r s
  · exact (withLoop (recurrent ct) (blocked y ct n) (Conv.symm r) (Conv.symm s)).symm

theorem oneLiteral (hc : Markers (n+1) c) (cx : Closed x) (ct : Closed t) :
    ∃ z, Witness n c x z ∧
    ∀ p q, Input (n+1) p → Input (n+1) q → Fails n x t p → Fails n x t q →
      (Answer n x p q ↔ Bit c z p q) := by
  obtain ⟨z,h,g⟩ := witness hc cx (cycleClosed ct)
  refine ⟨z,h,?_⟩
  intro p q a b l r
  refine ⟨sound hc a b g,?_⟩
  intro j
  apply Classical.byContradiction
  intro d
  exact distinguishes cx a b d (lone (recurrent ct) (blocked l ct n) (blocked r ct n)
    ((answer hc a b g).mp j))

theorem necessary (hc : Markers (n+1) c) (cx : Closed x)
    (a : Input (n+1) p) (b : Input (n+1) q) (j : Input (n+1) u) (k : Input (n+1) w)
    (s : ∀ z, Witness n c x z → Bit c z p q → Bit c z u w)
    (y : Answer n x p q) (d : ¬ Answer n x u w) :
    Repeated (sub (row n x) u) ∧ Repeated (sub (row n x) w) := by
  have g (t) (ct : Closed t) (e : Fails n x t u ∨ Fails n x t w) : False := by
    obtain ⟨z,h,f⟩ := witness hc cx frozenLoop.closed
    obtain ⟨z',h',f'⟩ := witness hc cx (cycleClosed ct)
    have r := (answer hc j k f).mp (s z h (sound hc a b f y))
    have r' := (answer hc j k f').mp (s z' h' (sound hc a b f' y))
    apply distinguishes cx j k d
    rcases e with l | l
    · exact withLoop (recurrent ct) (blocked l ct n) r r'
    · exact (withLoop (recurrent ct) (blocked l ct n) (Conv.symm r) (Conv.symm r')).symm
  constructor
  · intro _ _ e t ct r
    exact g t ct (.inl ⟨_,_,e,r⟩)
  · intro _ _ e t ct r
    exact g t ct (.inr ⟨_,_,e,r⟩)

theorem Fails.weaken (a : Fails n x t p) (e : Has t u) : Fails n x u p := by
  obtain ⟨_,_,g,k⟩ := a
  exact ⟨_,_,g,fun j h => k j (e.trans h)⟩

theorem joint (l : List T) (h : ∀ p ∈ l, ∃ t, Closed t ∧ Fails n x t p) :
    ∃ t, Closed t ∧ ∀ p ∈ l, Fails n x t p := by
  induction l with
  | nil => exact ⟨_,frozenLoop.closed,by simp⟩
  | cons p l ih =>
    obtain ⟨t,c,f⟩ := h p (by simp)
    obtain ⟨u,d,g⟩ := ih (fun q j => h q (by simp [j]))
    refine ⟨ap t u,⟨c,d⟩,?_⟩
    intro q j
    rcases List.mem_cons.mp j with rfl | k
    · exact f.weaken (.left .here)
    · exact (g q k).weaken (.right .here)

theorem finite (hc : Markers (n+1) c) (cx : Closed x) (l : List T)
    (h : ∀ p ∈ l, ¬ Repeated (sub (row n x) p)) :
    ∃ z, Witness n c x z ∧ ∀ p ∈ l, ∀ q ∈ l,
      Input (n+1) p → Input (n+1) q → (Answer n x p q ↔ Bit c z p q) := by
  have g : ∀ p ∈ l, ∃ t, Closed t ∧ Fails n x t p := by
    intro p j
    apply Classical.byContradiction
    intro o
    apply h p j
    intro _ _ r t ct a
    exact o ⟨t,ct,_,_,r,a⟩
  obtain ⟨_,ct,v⟩ := joint l g
  obtain ⟨z,o,e⟩ := oneLiteral hc cx ct
  exact ⟨z,o,fun p a q b j k => e p q j k (v p a) (v q b)⟩

end FrontierResearch.Hierarchy.Permanent
