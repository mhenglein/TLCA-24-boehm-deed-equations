import FrontierResearch.Plotkin

namespace FrontierResearch
open T

theorem Rows.identity (a) : ap ident a ≈β a := (Par.beta (idle _) (idle _)).conv

end FrontierResearch

namespace FrontierResearch.Universal
open T Plotkin Rows Trace
local infixl:72 " ⬝ " => T.ap

/-- Guard both children. The final argument is always an application, even under binders. -/
def compile (d : T) : T → T
  | v i => v i
  | lam p => lam (compile (wk d) p)
  | ap f a => d ⬝ compile d f ⬝ (d ⬝ compile d a)

theorem compiled {m d t} (hd : Input m d) (ht : Scope m t) :
    Scope m (compile d t) ∧ Normal (compile d t) := by
  induction t generalizing m d with
  | v => exact ⟨ht,trivial⟩
  | lam _ ih =>
    exact ih ⟨scopeRen hd.1 (fun _ i => Nat.succ_lt_succ i),
      renHead hd.2.1 _,renNormal hd.2.2 _⟩ ht
  | ap _ _ f a =>
    obtain ⟨i,j⟩ := f hd ht.1
    obtain ⟨u,w⟩ := a hd ht.2
    exact ⟨⟨⟨hd.1,i⟩,hd.1,u⟩,by simp [Head],⟨hd.2.1,hd.2.2,j⟩,hd.2.1,hd.2.2,w⟩

theorem runCompile {d} {s : Env} (e : sub s d ≈β ident) (t) :
    sub s (compile d t) ≈β sub s t := by
  induction t generalizing d s with
  | v => exact .refl _
  | lam _ ih =>
    apply Conv.abs
    apply ih
    rw [throughWk]
    exact e.map (ren Nat.succ) (fun j => j.rename _)
  | ap _ _ f a => exact ((e.app (f e)).trans (identity _)).app ((e.app (a e)).trans (identity _))

def pack (x : T) := pair ident x
def data (a : T) := a ⬝ second
def driver (a : T) := a ⬝ konst

theorem packClosed {x} (hx : Closed x) : Closed (pack x) :=
  ⟨⟨Nat.zero_lt_succ _,by simp [wk,ident,up]⟩,scopeRen hx (fun _ i => Nat.succ_lt_succ i)⟩

theorem packCongr {x y} (e : x ≈β y) : pack x ≈β pack y :=
  ((Conv.refl _).app (e.map (ren Nat.succ) (fun j => j.rename _))).abs

theorem retract {a x} (e : a ≈β pack x) : data a ≈β x :=
  (e.app (.refl second)).trans (secondOf ident x)

theorem start {a} (e : a ≈β pack (data a)) : driver a ≈β ident :=
  (e.app (.refl konst)).trans (firstOf ident (data a))

theorem subPack (s x) : sub s (pack x) = pack (sub s x) := subPair s ident x

/-- A closed program is first made safe to put in a normal form, then applied
to a normal argument. The extra driver keeps the outer call neutral as well. -/
def call (a t x : T) := driver a ⬝ compile (driver a) t ⬝ x

theorem callInput {m i t x} (hi : i < m) (ht : Closed t)
    (hx : Scope m x) (nx : Normal x) : Input m (call (v i) t x) := by
  have h : Input m (driver (v i)) := by simp [Input,driver,Neutral,Head,hi,konst]
  obtain ⟨u,w⟩ := compiled h (bigger ht m)
  exact ⟨⟨⟨h.1,u⟩,hx⟩,by simp [call,Head],by simp [Head],⟨h.2.1,h.2.2,w⟩,nx⟩

theorem runCall {s : Env} {a t} (ht : Closed t) (e : sub s a ≈β pack (data (sub s a))) (x) :
    sub s (call a t x) ≈β t ⬝ sub s x := by
  have i : sub s (driver a) ≈β ident := start e
  have j := runCompile i t
  rw [fixed ht] at j
  exact ((i.app j).trans (identity _)).app (.refl _)

/-- The original predicate on an unpacked first slot. -/
def Fits (f g a : T) := a ≈β pack (data a) ∧ Solves f g (data a)

theorem packIff (f g x) : Fits f g (pack x) ↔ Solves f g x := by
  have e := retract (a:=pack x) (.refl _)
  have j := changeSides ((Conv.refl f).app e) ((Conv.refl g).app e)
  exact ⟨fun h => j.mp h.2,fun h => ⟨packCongr e.symm,j.mpr h⟩⟩

theorem fitsInst {f g a} (hf : Closed f) (hg : Closed g) (h : Fits f g a) (s) :
    Fits f g (sub s a) := by
  have u := h.1.inst s
  rw [subPack] at u
  have j := Conv.inst h.2 s
  rw [sub,sub,fixed hf,fixed hg] at j
  exact ⟨u,j⟩

theorem rowFits {f g} (hf : Closed f) (hg : Closed g) (x n) :
    Fits f g (row n x n) ↔ Fits f g x := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    change Fits f g (wk (row n x n)) ↔ _
    refine Iff.trans ?_ ih
    constructor
    · intro h
      have e := fitsInst hf hg h (one ident)
      rw [dropWk] at e
      exact e
    · intro h
      have e := renSub (row n x n) Nat.succ v
      rw [subId] at e
      rw [wk,e]
      exact fitsInst hf hg h _

end FrontierResearch.Universal
