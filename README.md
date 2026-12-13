# TLCA 24 · What can a deed equation tell us?

[Four-page paper](output/pdf/deeds.pdf) · [Lean theorem](formal/FrontierResearch.lean#L39) · [Original question](https://tlca.di.unito.it/opltlca/problem24.pdf) · [Source notes](sources/README.md)

**Fix the first argument and vary the rest.** Take F = λab.a and G = λab.b. No closed X makes the constant function λb.X equal to the identity. Yet the encoded equation just asks for S F = S G. For every X the table S = λz.z X X passes. Replacing its second X by a fresh variable exposes the failure.

## What works

For closed beta normal forms with the **same positive number of leading lambdas**, make a table that returns X at the first marker and distinct fresh variables at the rest. Then F X and G X are beta equal exactly when the table solves the encoded equation.

There is an exact version using **only closed tests**. Replace the variables by arbitrary closed terms. One bound must work across all these tests on the number of parallel beta rounds needed to reach a common term. Equivalently, for a proposed pair of round counts, one specially chosen closed test certifies that join. The [proof](research/claims/C003.md) works even when X never normalizes. It gives no search cutoff.

If both remaining bodies normalize, [one sufficiently large closed test](research/claims/C004.md) works without a bound on proof length. Simply passing every closed test with one fixed first value can fail in general by [Plotkin's counterexample](research/questions/Q001.md). If the arities are withheld, even [identical normalized codes](research/claims/C002.md) can hide opposite answers about solvability.

## What remains open

At fixed common arity, could two pairs have the same **entire** set of closed encoded solutions and different sets of original solutions? The pointwise counterexample leaves [that question](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/4) open. This is a precise answer to one reading of Böhm's koan. We make no claim of priority or official resolution.

## Verify

From the repository root with Python 3.11+ and Lean 4.33.1 on PATH, run

```sh
python3 scripts/check_formal.py
```

The [Lean guide](formal/README.md) links definitions, controls and the axiom audit. Projection markers need no external theorem. The general decoder and the Plotkin example have [explicit literature dependencies](sources/README.md).

[State](STATE.md) · [Claim index](research/INDEX.md) · [Review](reviews/README.md) · [Reproduction](docs/reproduction.md) · [Paper source](paper/deeds.tex)
