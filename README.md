# TLCA 24 · Sharp recovery and loss in deed equations

[Read the paper](output/pdf/tlca24.pdf) · [Check the Lean proof](formal/README.md) · [Original question](https://tlca.di.unito.it/opltlca/problem24.pdf) · [Sources](sources/README.md)

**One argument is the exact boundary.** With one argument, all closed solutions of the encoded equation determine the original solutions. With two or more, the same closed answers can hide the solutions of any equation in one unknown.

Take K = λab.a and J = λab.b. No closed X solves K X =β J X. That would make a constant function equal to the identity. But with K and J as markers, the encoded equation just asks whether S K =β S J. Every table S = λz.z X X passes. Replacing the second X by a fresh variable exposes the failure.

## How many tests?

Write F = λx₁…xₘ.P and D(F) = λs.F (s c₁) … (s cₘ). Use the same markers for G. A test supplies the truth value of D(F) S =β D(G) S. To check a proposed X, substitute X in each first slot and leave the other variables free. Call the resulting bodies the residuals.

At fixed arity m ≥ 2 choose tests before seeing the two inputs. They may depend on the markers, decoder and X.

| Assumption | Sufficient and worst-case necessary | Lean |
| --- | --- | --- |
| Both residuals have normal forms | One closed test | [fixedTests](formal/FrontierResearch/Fixed.lean#L139) |
| At least one has a normal form | Two closed tests, both must pass | [fixedTests](formal/FrontierResearch/Fixed.lean#L139) and [optimal](formal/FrontierResearch/Optimal.lean#L77) |
| No normalization promise | One open test with one free occurrence. All closed answers can fail to determine membership. | [oneFree](formal/FrontierResearch/Sharp.lean#L63) and [classification](formal/FrontierResearch/Rows.lean#L206) |

These are logical equivalences. Testing beta equality need not terminate. For a different criterion using proof lengths see Appendix A.

## What all closed answers can miss

Give [the construction](formal/FrontierResearch/Universal.lean#L178) any equation M(x) =β N(x). It returns three normal forms F,G,R at any chosen arity m ≥ 2. Every prefix binder occurs. Both equations have the same closed encoded solutions for every admissible shared marker list.

| Original equation | Original solutions |
| --- | --- |
| F A =β G A | Exactly the beta classes of λp.p I X for closed solutions X of the submitted equation |
| F A =β R A | None, even for open A |

Here I = λz.z. Applying the pair to J recovers X. For example, submit x =β Ω, where Ω = (λz.z z)(λz.z z). The first set is then the class of λp.p I Ω. The common encoded set may depend on the submitted equation.

## Scope

Use closed beta normal inputs of known common positive arity and distinct closed beta-eta normal markers. Equality uses beta alone. General recovery uses the [finite separation theorem](sources/README.md) to get a decoder. Lean makes that hypothesis explicit and supplies a decoder for projection markers. The negative results need no decoder.

The [eta-free variant](research/questions/Q002.md) remains open for entire sets. [One first entry](formal/FrontierResearch/Slice.lean#L22) can still mislead. A [separating tuple](formal/FrontierResearch/Eta.lean#L96) rules out the current proof strategy for that variant. The results answer precise readings of Böhm's question. We make no priority claim.

## Verify

Use Python 3.11+ and Lean 4.33.1. No external Lean packages are required.

```sh
python3 scripts/check_formal.py
```

To build and replay just the single-file version, run `python3 scripts/standalone.py --check`. The [verification guide](docs/reproduction.md) covers the self-contained file, clean builds and PDF checks.

[State](STATE.md) · [Claim index](research/INDEX.md) · [Reviews](reviews/README.md) · [Evidence](results/README.md) · [Paper source](paper/tlca24.tex) · [Cite](CITATION.cff)
