import FrontierResearch.Hierarchy.PointProjection

/-! Curried heads read their arguments as a single Church tuple.
The zero-argument tuple is the identity. No η-rule is used. -/
namespace FrontierResearch.Hierarchy.Slide
open T Trace Layer Plotkin
open OpenLaw (Ctx enter ticket)
local infixl:72 " ⬝ " => T.ap

def curry (k : Nat) (h : T) := wrap k (raw (over k h) (table k v))
def title (k : Nat) (x : T) := wrap k (over k (ticket x) ⬝ table k v)
def Exposes (k : Nat) (x : T) := ∃ t, x ≈β wrap k t

variable {n k d : Nat} {p q x y : T} {m : Model} {e : Ctx} {σ τ : Env}

theorem tableSub (σ n a) : sub σ (table n a) = table n (fun i => sub σ (a i)) := by
  simp only [table,sub,subFeed,throughWk]
  rfl

theorem tableEq (h : ∀ i, i < n → σ i = τ i) : table n σ = table n τ := by
  have all (k t) (g : ∀ i, i < k → σ i = τ i) :
      feed k t (fun i => wk (σ i)) = feed k t (fun i => wk (τ i)) := by
    induction k generalizing t with
    | zero => rfl
    | succ k ih => rw [feed,feed,g _ (Nat.lt_succ_self _),ih _ (fun _ j => g _ (by omega))]
  exact congrArg lam (all _ (v 0) h)

theorem subCurry (σ k h) : sub σ (curry k h) = curry k (sub σ h) := by
  rw [curry,subWrap,subRaw,over,Program.subUnder,tableSub]
  rw [tableEq (τ:=v) (σ:=fun i => sub (under k σ) (v i)) (n:=k)
    (fun _ j => Diagram.localSlot σ j)]
  rfl

theorem tableApply (k a x) : table k a ⬝ x ≈β feed k x a := by
  unfold table
  apply Conv.trans (Par.beta (idle _) (idle _)).conv
  simp only [subFeed,sub,dropWk,one]
  exact .refl _

theorem atCurry (k h a) : feed k (curry k h) a ≈β raw h (table k a) := by
  apply (full ..).trans
  rw [subRaw,over,subRen,show (fun i => fill k a v (i+k)) = v from funext (fun i => fillAbove ..),
    subId,tableSub]
  rw [tableEq (σ:=fun i => sub (fill k a v) (v i)) (τ:=a) (n:=k)
    (fun _ j => FrontierResearch.slot j _ _)]
  exact .refl _

theorem overTicket (d x) : over d (ticket x) = ticket (over d x) := by
  simp only [over,OpenLaw.asSub,OpenLaw.ticketSub]

theorem exposesTitle (h : Exposes k x) : title k x ≈β x := by
  obtain ⟨t,g⟩ := h
  apply Conv.trans _ g.symm
  apply (wrap_iff ..).mpr
  rw [overTicket]
  apply (OpenLaw.ticketApp ..).trans
  apply (tableApply ..).trans
  have e := plug k t (fun i => T.v (i+k)) T.v
  rw [refill,subId] at e
  have eq := (feedEq (a:=T.v) (b:=T.v) (n:=k) (g.inst (fun i => T.v (i+k)))
      (fun _ _ => .refl _)).trans e
  rwa [← OpenLaw.asSub] at eq

theorem cKey (a) : Closed (key a) := (Budget.gateData _).1

theorem cCurry (a k) : Closed (curry k (key a)) := by
  apply (scopeWrap ..).mpr
  rw [overClosed (cKey _)]
  have s : Scope k (table k v) := tableScope (fun _ b => b)
  have h := bigger (cKey a) k
  have g (i : Nat) (r : i < 4) := bigger (selectorClosed r) k
  have b : Scope k ident := Nat.zero_lt_succ _
  exact ⟨⟨⟨⟨⟨h,h⟩,g 1 (by decide)⟩,s⟩,⟨⟨⟨⟨⟨h,h⟩,g 2 (by decide)⟩,s⟩,b⟩,b⟩⟩,b⟩

end FrontierResearch.Hierarchy.Slide
