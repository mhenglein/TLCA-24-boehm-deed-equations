# TLCA 24 · Sharp recovery and loss in deed equations

[Read the paper](output/pdf/tlca24.pdf) · [Check the Lean proof](formal/README.md) · [Original question](https://tlca.di.unito.it/opltlca/problem24.pdf) · [Sources](sources/README.md)

**Zero internal eta redexes guarantee recovery. One can hide the solutions of any equation at arity two or higher.** [Sharp boundary and proof](research/claims/C017.md).

At arity two, write each input as λab.P. The entire closed solution set of the encoded equation determines the original solutions, even when a proposed solution diverges. An eta redex is a subterm λz.M z where z is absent from the free variables of M.

| Closed inputs of the same arity | One argument | Two or more arguments |
| --- | --- | --- |
| Beta normal | Recovery | [Loss is possible](research/claims/C011.md) |
| Beta normal with eta-free bodies | Recovery | [Recovery](research/questions/Q002.md) |

Recovery here means that two equations with the same closed encoded solutions have the same original solutions. In the eta-free case even inclusion transfers. All equations use beta equality.

Take K = λab.a and J = λab.b. No closed X solves K X =β J X. That would make a constant function equal to the identity. But with K and J as markers, the encoded equation just asks whether S K =β S J. Every table S = λz.z X X passes. Replacing the second X by a fresh variable exposes the failure.

## Why the entire set matters

Suppose X solves just the first of two binary equations. Substitute X for a and leave b fresh in the four bodies. The first pair agrees and the second pair differs. The [finite pattern theorem](formal/FrontierResearch/Finite.lean#L23) reproduces those comparisons at a closed pair A,B. A [closed decoder](formal/FrontierResearch/Decoder.lean#L144) turns that pair into one test that separates the encoded equations.

The test can depend on all four bodies. It may have to [change the first entry](formal/FrontierResearch/Boundary.lean#L49), even if every test reading X there succeeds. See [Theorem 3 and its proof](output/pdf/tlca24.pdf#page=10), [the binary case](formal/FrontierResearch/Finite.lean#L100) and [all arities](formal/FrontierResearch/Finite.lean#L132).

## How many fixed tests?

Write F = λx₁…xₘ.P and D(F) = λs.F (s c₁) … (s cₘ). Use the same markers for G. A test supplies the truth value of D(F) S =β D(G) S. To check a proposed X, substitute X in each first slot and leave the other variables free. Call the resulting bodies the residuals.

For general beta normal inputs at fixed arity m ≥ 2 choose tests before seeing the two inputs. They may depend on the markers, decoder and X.

| Assumption | Sufficient and worst-case necessary | Lean |
| --- | --- | --- |
| Both residuals have normal forms | One closed test | [fixedTests](formal/FrontierResearch/Fixed.lean#L139) |
| At least one has a normal form | Two closed tests, both must pass | [fixedTests](formal/FrontierResearch/Fixed.lean#L139) and [optimal](formal/FrontierResearch/Optimal.lean#L77) |
| No normalization promise | One open test with one free occurrence. All closed answers can fail to determine membership. | [oneFree](formal/FrontierResearch/Sharp.lean#L63) and [classification](formal/FrontierResearch/Rows.lean#L206) |

These are logical equivalences. Testing beta equality need not terminate. For a different criterion using proof lengths see Appendix A.

## What all closed answers can miss when eta redexes are allowed

Give [the construction](formal/FrontierResearch/Universal.lean#L195) any equation M(x) =β N(x). It returns three normal forms F,G,R at any chosen arity m ≥ 2. Every prefix binder occurs. The only eta redex in the three inputs is in R. Both equations have the same closed encoded solutions for every admissible shared marker list.

| Original equation | Original solutions |
| --- | --- |
| F A =β G A | Exactly the beta classes of λp.p I X for closed solutions X of the submitted equation |
| F A =β R A | None, even for open A |

Here I = λz.z. Applying the pair to J recovers X. For example, submit x =β Ω, where Ω = (λz.z z)(λz.z z). The first set is then the class of λp.p I Ω. The common encoded set may depend on the submitted equation.

## Scope

Use closed beta normal inputs of known common positive arity and the same distinct closed beta-eta normal markers for both equations. Lean now proves the [finite separation consequence](research/claims/C014.md) for every admissible marker family. The earlier fixed-test theorems take the decoder as an explicit parameter.

The results address precise readings of [Böhm’s open-ended question](research/problem.md). The finite pattern argument uses classical choice and gives no decision procedure for beta equality. We make no priority claim.

## Verify

Use Python 3.11+ and Lean 4.33.1. No external Lean packages are required.

```sh
python3 scripts/check_formal.py
```

To build and replay just the single-file version, run `python3 scripts/standalone.py --check`. The [verification guide](docs/reproduction.md) covers the self-contained file, clean builds and PDF checks.

[State](STATE.md) · [Claim index](research/INDEX.md) · [Reviews](reviews/README.md) · [Evidence](results/README.md) · [Paper source](paper/tlca24.tex) · [Cite](CITATION.cff)
