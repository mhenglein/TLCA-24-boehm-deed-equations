# TLCA 24 · What can a deed equation tell us?

[Four-page proof and two appendices](output/pdf/whole-relation.pdf) · [Lean theorem](formal/FrontierResearch/Rows.lean#L227) · [Recovery criteria](output/pdf/deeds.pdf) · [Böhm's question](https://tlca.di.unito.it/opltlca/problem24.pdf)

**With one argument, the closed solutions determine the original solutions. With two or more, they can hide even whether a solution exists.** This holds for every fixed positive arity. We use closed beta normal inputs, shared distinct closed beta-eta normal markers and pure beta conversion. Neither candidate has to normalize.

## What the whole set can miss

Let I = λx.x and Ω = (λx.x x)(λx.x x). For each fixed arity at least two, the [same three inputs](research/claims/C005.md) work for any allowed marker list.

| Original equation | Closed solutions | Closed solutions after encoding |
| --- | --- | --- |
| F X =β G X | Exactly the terms beta equal to I | A set E |
| F X =β J X | None | The same E |

For each marker list, E contains λz.I and excludes λz.Ω. The equality covers **every** closed test. At arity one, testing λz.X recovers the answer for any closed X.

## What extra information works

Take two projections F = λab.a and G = λab.b as inputs and markers. No closed X makes λb.X equal to the identity. Yet the encoded equation just asks for S F =β S G. Every table S = λz.z X X passes. Replacing its second X by a fresh variable exposes the failure.

- With a decoder, a [generic table](research/claims/C001.md) returns X at the first marker and distinct fresh variables at the rest. It solves the encoded equation exactly when X solves the original.
- With only closed tables, a [single bound on parallel reduction depth](research/claims/C003.md) across all substitutions recovers the same criterion. For proposed counts, [one closed test](research/claims/C004.md) suffices. If both residual bodies normalize, one sufficiently large test works without counting rounds.
- At known common arity, the normalized code itself [identifies the input](research/claims/C002.md). Forgetting the arity or keeping only the closed solution set can lose information.

These are precise readings of Böhm's open-ended question. We make no priority claim. The [source notes](sources/README.md) distinguish borrowed results, independent checks and the scope of the two papers.

## Verify

With Python 3.11+ and Lean 4.33.1 on PATH, run from the repository root

```sh
python3 scripts/check_formal.py
```

The [Lean guide](formal/README.md) explains the statements and the 203-declaration audit. The classification needs no outside existence theorem. A [standalone binary proof](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/ce9f693b375232e744b23e0a7f56dab3dd4eee2b/standalone/A003Guard.md) checks the guard separately and shares the closed stream and witness construction.

[State](STATE.md) · [Claim index](research/INDEX.md) · [Reviews](reviews/README.md) · [Evidence](results/README.md) · [Reproduction](docs/reproduction.md) · [Paper sources](paper/)
