import FrontierResearch.Graph

/-! Finite closure of the forced equalities of an edge graph. -/
namespace FrontierResearch.Graph
open T

/- A colour merge identifies the current class of `x` with that of `y`. -/
def merge (c : Nat → Nat) (x y : Nat) : Nat → Nat :=
  let fromClass := c x
  let toClass := c y
  fun i => let j := c i; if j = fromClass then toClass else j

def pairs (es : List Edge) : List (Edge × Edge) :=
  es.flatMap (fun e => es.map (fun f => (e, f)))

def key (c : Nat → Nat) (ef : Edge × Edge) : Bool :=
  decide (c ef.1.src = c ef.2.src) && decide (ren c ef.1.arg = ren c ef.2.arg)

def bad (c : Nat → Nat) (ef : Edge × Edge) : Bool :=
  key c ef && decide (c ef.1.dst ≠ c ef.2.dst)

def badPairs (es : List Edge) (c : Nat → Nat) : List (Edge × Edge) :=
  (pairs es).filter (bad c)

def outputPairs (es : List Edge) (c : Nat → Nat) : List (Edge × Edge) :=
  (pairs es).filter (fun ef => decide (c ef.1.dst ≠ c ef.2.dst))

def loop (es : List Edge) : Nat → (Nat → Nat) → Nat → Nat
  | 0, c => c
  | n+1, c =>
      match badPairs es c with
      | [] => c
      | (e, f) :: _ => loop es n (merge c e.dst f.dst)

def close (es : List Edge) (p q : Nat) : Nat → Nat :=
  loop es (pairs es).length (merge id p q)

def Idempotent (c : Nat → Nat) : Prop := ∀ i, c (c i) = c i

theorem merge_eq_of_eq {c x y i j} (h : c i = c j) :
    merge c x y i = merge c x y j := by
  simp [merge, h]

theorem merge_forces (c : Nat → Nat) (x y : Nat) :
    merge c x y x = merge c x y y := by
  simp [merge]

theorem merge_idempotent {c : Nat → Nat} {x y : Nat}
    (hc : Idempotent c) : Idempotent (merge c x y) := by
  intro i
  unfold merge
  by_cases h : c i = c x
  · by_cases h' : c (c y) = c x
    · simp [h, h']
    · simp [h, hc y]
  · simp [h, hc i]

theorem bad_mem_output {es : List Edge} {c : Nat → Nat} {ef : Edge × Edge}
    (h : ef ∈ badPairs es c) : ef ∈ outputPairs es c := by
  simp only [badPairs, outputPairs, List.mem_filter] at h ⊢
  rcases h with ⟨hp, hb⟩
  have hb' :
      (c ef.1.src = c ef.2.src ∧ ren c ef.1.arg = ren c ef.2.arg) ∧
        c ef.1.dst ≠ c ef.2.dst := by
    simpa [bad, key] using hb
  exact ⟨hp, by simpa using hb'.2⟩

/-- Even when new keys collide, every merge strictly decreases the list
of pairs with distinct outputs. Duplicated edges cause no problem. -/
theorem output_length_merge_lt {es : List Edge} {c : Nat → Nat}
    {e f : Edge} (h : (e, f) ∈ badPairs es c) :
    (outputPairs es (merge c e.dst f.dst)).length < (outputPairs es c).length := by
  let d := merge c e.dst f.dst
  let distinct (z : Edge × Edge) := decide (d z.1.dst ≠ d z.2.dst)
  have cut : List.filter distinct (outputPairs es c) = outputPairs es d := by
    unfold outputPairs
    rw [List.filter_filter]
    apply List.filter_congr
    intro z _
    by_cases eq : c z.1.dst = c z.2.dst
    · have eq' : d z.1.dst = d z.2.dst := merge_eq_of_eq eq
      simp [distinct,eq,eq']
    · simp [distinct,eq]
  have sub : (outputPairs es d).Sublist (outputPairs es c) := cut ▸ List.filter_sublist
  apply Nat.lt_of_le_of_ne sub.length_le
  intro same
  have before := bad_mem_output h
  rw [← sub.length_eq.mp same] at before
  have ne : d e.dst ≠ d f.dst := of_decide_eq_true (List.mem_filter.mp before).2
  exact ne (merge_forces c e.dst f.dst)

theorem bad_nil_of_output_nil {es : List Edge} {c : Nat → Nat}
    (h : outputPairs es c = []) : badPairs es c = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro ef hb
  have ho := bad_mem_output hb
  rw [h] at ho
  exact (List.not_mem_nil ho)

theorem loop_no_bad_of_fuel {es : List Edge} {fuel : Nat} {c : Nat → Nat}
    (hf : (outputPairs es c).length ≤ fuel) :
    badPairs es (loop es fuel c) = [] := by
  induction fuel generalizing c with
  | zero =>
      have hz : (outputPairs es c).length = 0 := Nat.eq_zero_of_le_zero hf
      exact bad_nil_of_output_nil (List.eq_nil_of_length_eq_zero hz)
  | succ fuel ih =>
      cases hbad : badPairs es c with
      | nil =>
          simp [loop, hbad]
      | cons ef rest =>
          have hem : ef ∈ badPairs es c := by
            rw [hbad]
            simp
          have hlt :
              (outputPairs es (merge c ef.1.dst ef.2.dst)).length <
                (outputPairs es c).length := output_length_merge_lt hem
          have hnext :
              (outputPairs es (merge c ef.1.dst ef.2.dst)).length ≤ fuel := by
            omega
          simpa [loop, hbad] using ih hnext

theorem loop_eq_of_eq {es : List Edge} {fuel : Nat} {c : Nat → Nat}
    {i j : Nat} (h : c i = c j) :
    loop es fuel c i = loop es fuel c j := by
  induction fuel generalizing c with
  | zero => exact h
  | succ fuel ih =>
      cases hbad : badPairs es c with
      | nil =>
          simp [loop, hbad, h]
      | cons ef rest =>
          simp only [loop, hbad]
          exact ih (merge_eq_of_eq h)

theorem close_eq (es : List Edge) (p q : Nat) :
    close es p q p = close es p q q := by
  unfold close
  exact loop_eq_of_eq (merge_forces id p q)

theorem close_consistent (es : List Edge) (p q : Nat) :
    Consistent es (close es p q) := by
  have hstable : badPairs es (close es p q) = [] := by
    unfold close
    apply loop_no_bad_of_fuel
    exact List.length_filter_le _ _
  intro e he f hf hsrc harg
  by_cases hout : close es p q e.dst = close es p q f.dst
  · exact hout
  · have hpair : (e, f) ∈ pairs es := by
      simp [pairs, he, hf]
    have hbad : (e, f) ∈ badPairs es (close es p q) := by
      apply List.mem_filter.mpr
      refine ⟨hpair, ?_⟩
      simp [bad, key, hsrc, harg, hout]
    rw [hstable] at hbad
    exact (List.not_mem_nil hbad).elim

theorem merge_respects_of_eq {c : Nat → Nat} {x y : Nat} {s : Env}
    (hr : Respects c s) (hxy : s x ≈β s y) :
    Respects (merge c x y) s := by
  intro i j hij
  by_cases hi : c i = c x
  · by_cases hj : c j = c x
    · exact hr i j (hi.trans hj.symm)
    · have hcol : c y = c j := by
        simpa [merge, hi, hj] using hij
      exact (hr i x hi).trans (hxy.trans (hr j y hcol.symm).symm)
  · by_cases hj : c j = c x
    · have hcol : c i = c y := by
        simpa [merge, hi, hj] using hij
      exact (hr i y hcol).trans (hxy.symm.trans (hr j x hj).symm)
    · have hcol : c i = c j := by
        simpa [merge, hi, hj] using hij
      exact hr i j hcol

theorem merge_respects_of_bad {es : List Edge} {c : Nat → Nat} {s : Env}
    {e f : Edge} (hc : Idempotent c) (hs : Holds es s) (hr : Respects c s)
    (h : (e, f) ∈ badPairs es c) :
    Respects (merge c e.dst f.dst) s := by
  have hb : bad c (e, f) = true := (List.mem_filter.mp h).2
  have hb' :
      (c e.src = c f.src ∧ ren c e.arg = ren c f.arg) ∧
        c e.dst ≠ c f.dst := by
    simpa [bad, key] using hb
  have hsrc : s e.src ≈β s f.src := hr e.src f.src hb'.1.1
  have hren : sub s (ren c e.arg) = sub s (ren c f.arg) :=
    congrArg (sub s) hb'.1.2
  rw [subRen, subRen] at hren
  have harg : sub s e.arg ≈β sub s f.arg := by
    obtain ⟨ne, he⟩ := Diagram.finiteScope e.arg
    obtain ⟨nf, hf⟩ := Diagram.finiteScope f.arg
    have left : sub s e.arg ≈β sub (fun i => s (c i)) e.arg :=
      subCongr he (fun i hi => hr i (c i) (hc i).symm)
    have right : sub s f.arg ≈β sub (fun i => s (c i)) f.arg :=
      subCongr hf (fun i hi => hr i (c i) (hc i).symm)
    have middle : sub (fun i => s (c i)) e.arg ≈β
        sub (fun i => s (c i)) f.arg := by
      rw [hren]
      exact .refl _
    exact left.trans (middle.trans right.symm)
  have hedge : s e.dst ≈β s f.dst := by
    have mem : e ∈ es ∧ f ∈ es := by
      simpa [pairs] using (List.mem_filter.mp h).1
    have left := hs e mem.1
    have right := hs f mem.2
    change ap (s e.src) (sub s e.arg) ≈β s e.dst at left
    change ap (s f.src) (sub s f.arg) ≈β s f.dst at right
    exact left.symm.trans ((hsrc.app harg).trans right)
  exact merge_respects_of_eq hr hedge

theorem loop_respects {es : List Edge} {fuel : Nat} {c : Nat → Nat} {s : Env}
    (hc : Idempotent c) (hs : Holds es s) (hr : Respects c s) :
    Respects (loop es fuel c) s := by
  induction fuel generalizing c with
  | zero => exact hr
  | succ fuel ih =>
      cases hbad : badPairs es c with
      | nil => simp [loop, hbad, hr]
      | cons ef rest =>
          simp only [loop, hbad]
          exact ih (merge_idempotent hc)
            (merge_respects_of_bad (e := ef.1) (f := ef.2) hc hs hr (by rw [hbad]; simp))

theorem close_forced {es : List Edge} {p q : Nat} {s : Env}
    (hs : Holds es s) (h : s p ≈β s q) : Respects (close es p q) s := by
  apply loop_respects (c := merge id p q)
  · apply merge_idempotent
    intro i
    rfl
  · exact hs
  · apply merge_respects_of_eq (c := id) (x := p) (y := q)
    · intro i j hij
      have : i = j := hij
      subst j
      exact .refl _
    · exact h

end FrontierResearch.Graph
