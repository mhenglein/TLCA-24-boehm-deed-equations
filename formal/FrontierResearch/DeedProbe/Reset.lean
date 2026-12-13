import FrontierResearch.DeedProbe.Wrap

/-! A single list of closed βη-normal arguments sends every closed
normal form of bounded height to I. The program to be simulated plays
no role in the bound. -/
namespace FrontierResearch.DeedProbe
open T Probe Rows

theorem spine {m p} (h : Input m p) :
    ∃ i xs, i < m ∧ xs.length ≤ ht p ∧ p = stack (v i) xs := by
  induction p with
  | v i => exact ⟨i,[],h.1,Nat.le_refl _,rfl⟩
  | lam => exact (h.2.1 _ rfl).elim
  | ap f a left _ =>
    obtain ⟨i,xs,hi,b,e⟩ := left ⟨h.1.1,h.2.2.1,h.2.2.2.1⟩
    refine ⟨i,xs ++ [a],hi,?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil,ht]
      omega
    · rw [stackJoin,← e]; rfl

theorem shape {m p} (c : Scope m p) (n : Normal p) :
    ∃ d i xs, i < m+d ∧ d+xs.length ≤ ht p ∧ p = wrap d (stack (v i) xs) := by
  induction p generalizing m with
  | lam p ih =>
    obtain ⟨d,i,xs,b,l,e⟩ := ih c n
    exact ⟨d+1,i,xs,by omega,by rw [ht]; omega,congrArg lam e⟩
  | v | ap =>
    obtain ⟨i,xs,b,l,e⟩ := spine ⟨c,by simp [Head],n⟩
    exact ⟨0,i,xs,b,by simpa using l,e⟩

def args (k : Nat) :=
  List.replicate k (wrap (2*k) ident) ++ List.replicate (2*k) ident

theorem safeConst (n) : Probe.Safe (wrap n ident) := by
  induction n with
  | zero => exact safeI
  | succ n ih =>
    refine ⟨Plotkin.bigger ih.1 1,ih.2.1,ih.2.2,?_⟩
    cases n <;> simp [ident]

theorem safeArgs {k x} (h : x ∈ args k) : Probe.Safe x := by
  rcases List.mem_append.mp h with h|h
  · rw [(List.mem_replicate.mp h).2]; exact safeConst _
  · rw [(List.mem_replicate.mp h).2]; exact safeI

/-- Discard the arbitrary arguments first. Enough identities remain
to fill every unused slot, and extra identities leave I unchanged. -/
theorem discard {n k} (xs : List T) (a : xs.length ≤ n) (b : n ≤ xs.length + k) :
    stack (stack (wrap n ident) xs) (List.replicate k ident) ≈β ident := by
  have eat (d t) : ap (wrap (d+1) ident) t ≈β wrap d ident := by
    apply Conv.trans (Par.beta (idle _) (idle _)).conv
    rw [fixed (safeConst d).1]
    exact .refl _
  induction n generalizing xs k with
  | zero =>
    obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    change stack ident (List.replicate k ident) ≈β ident
    clear b
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      rw [List.replicate_succ]
      exact (stackCongr (identity ident) _).trans ih
  | succ n ih =>
    cases xs with
    | cons x xs =>
      exact (stackCongr (stackCongr (eat n x) xs) _).trans
        (ih xs (by simpa using a) (by simp only [List.length_cons] at b; omega))
    | nil =>
      simp only [List.length_nil,Nat.zero_add] at b
      cases k with
      | zero => omega
      | succ k =>
        rw [List.replicate_succ]
        exact (stackCongr (eat n ident) _).trans (ih [] (by simp) (by simp; omega))

/-- A head variable from a prefix of length d is replaced by the
constant. It sees the old arguments and k-d surplus constants. -/
theorem atHead {d i k} (xs : List T) (hi : i < d) (hd : d ≤ k) (hx : xs.length ≤ k) :
    stack (wrap d (stack (v i) xs)) (args k) ≈β ident := by
  let w := wrap (2*k) ident
  let σ := fill d (fun _ => w) v
  have first : stack (wrap d (stack (v i) xs)) (List.replicate d w) ≈β
      stack w (xs.map (sub σ)) := by
    rw [copies]
    apply Conv.trans (full ..)
    rw [stackMap,sub,slot hi]
    exact .refl _
  have parts : List.replicate k w = List.replicate d w ++ List.replicate (k-d) w := by
    rw [List.replicate_append_replicate,Nat.add_sub_of_le hd]
  unfold args
  rw [parts,stackJoin,stackJoin]
  apply Conv.trans (stackCongr (stackCongr first _) _)
  rw [← stackJoin w]
  apply discard (n:=2*k) _ _ (Nat.le_add_left _ _)
  simp only [List.length_append,List.length_map,List.length_replicate]
  omega

theorem reset {k t} (c : Closed t) (n : Normal t) (h : ht t ≤ k) :
    stack t (args k) ≈β ident := by
  obtain ⟨d,i,xs,b,l,rfl⟩ := shape c n
  exact atHead xs (by omega) (by omega) (by omega)

theorem common {m} {c : Env} (cl : ∀ i, i < m → Closed (c i))
    (nf : ∀ i, i < m → Normal (c i)) :
    ∃ xs, Resets m c xs := by
  obtain ⟨k,b⟩ := Observe.finiteBound m (fun i => ht (c i))
  exact ⟨args k,fun _ => safeArgs,fun i hi => reset (cl i hi) (nf i hi) (b i hi)⟩

end FrontierResearch.DeedProbe
