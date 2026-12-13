# C028 · Primitive-recursive enumeration of raw syntax

13 December 2026 · issue 41 · branch `codex/TLCA-24-enumerate` · base
`7a492e5457b625271144100f5860cd516997cfa6`.

## Target

Prove a total surjection from `Nat` onto the raw de Bruijn trees

```text
T ::= v i | ap T T | lam T.
```

The exported program must be expressible using simply typed lambda terms,
`Nat.rec`, `Nat.zero`, `Nat.succ`, products, arrows, and the constructors of
`T`. In particular, it must not depend on `List`, division, search, or a
lambda-term representation.

## Construction

`formal/FrontierResearch/Enumerate.lean` defines the following program.

1. `add`, `triangular`, `diag`, and `pairCode` enumerate `Nat × Nat` by
   diagonals. The invariant is

   ```text
   diag (pairCode j i) = (i,j).
   ```

   The transition is

   ```text
   (0,j)     ↦ (j+1,0)
   (i+1,j)   ↦ (i,j+1).
   ```

   `pairCode j i` is defined by primitive recursion on `j`; its zero case is
   the triangular number of `i`, and each successor moves one place along a
   diagonal.

2. `split3` cycles through `(k,0)`, `(k,1)`, `(k,2)` and then advances to
   `(k+1,0)`. `code tag k` is the inverse-format constructor code: zero is a
   variable, one is an application, and two is a lambda.

3. `fuelDecode` is primitive recursion on a fuel natural. At fuel zero it
   returns `v 0`. At successor fuel it reads `split3 n`; variables return
   `v k`, applications decode the two coordinates of `diag k`, and lambdas
   decode `k` directly.

4. The exported enumerator is

   ```lean
   enumerate n := fuelDecode (Nat.succ n) n
   ```

   Every recursive address used by an application has strictly smaller code,
   so the one extra unit of fuel is enough.

The helper `codeOf` is proof-only: it computes a structural witness for a
given tree and is not used by `enumerate` or any generated lambda program.

## Ordinary proof

Define, only for the proof, the address

```text
codeOf (v i)   = code 0 i
codeOf (ap f a) = code 1 (pairCode (codeOf a) (codeOf f))
codeOf (lam b) = code 2 (codeOf b).
```

The diagonal invariant follows by induction on j. Its base
uses induction on i to compute the point at the ith triangular number. The
step uses `diagStep`; the auxiliary `iterDiag_succ_from` states that taking
`i+1` steps from `(i,j)` reaches `(i+j+1,0)`. Induction over n with the displayed step gives
`(diag n).1 ≤ n` and `(diag n).2 ≤ n`.

The code splitter is proved by induction on `k`:

```text
split3 (code 0 k) = (k,0)
split3 (code 1 k) = (k,1)
split3 (code 2 k) = (k,2).
```

The main lemma is the fuelled statement

```lean
fuel_code : ∀ t fuel, codeOf t < fuel →
  fuelDecode fuel (codeOf t) = t
```

Induct on `t`. Variables reduce through the zero tag. For a lambda, the
bound `succ (codeOf b) ≤ code 2 (codeOf b)` gives
`codeOf b < fuel` after the outer successor case. For an application, the
corresponding bound for tag one gives the pair base below `fuel`; the diagonal
coordinate bounds then give both child addresses below `fuel`. The induction
hypotheses decode both children, and `split3_code_one` plus `diag_pair` finish
the constructor equality.

Taking `fuel = codeOf t + 1` gives

```lean
theorem covers (t : T) : ∃ n, enumerate n = t
theorem enumeration_surjective : Function.Surjective enumerate
```

Thus the natural address of each tree gives its own sufficient fuel.

## Verification

Check the module in the pinned project with
`lake build FrontierResearch.Enumerate` from the formal directory.
The enumeration worker proved the coverage lemma in isolation.
The A011 audit also checks its inclusion in the common import.

## Remaining limits

This establishes only the raw-syntax enumeration needed by the later
realization work. It does not prove any lambda realization theorem, beta
correctness theorem, or result about the TLCA-24 deed equation itself.
