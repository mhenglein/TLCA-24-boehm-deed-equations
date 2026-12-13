# TLCA 24 · Sharp recovery and loss in deed equations

[Working paper (PDF)](output/pdf/tlca24.pdf) · [Editable LaTeX](paper/tlca24.tex) · [Check the Lean proof](formal/README.md) · [Original question](https://tlca.di.unito.it/opltlca/problem24.pdf) · [Sources](sources/README.md)

**Recovery holds for eta-free bodies exactly when the two arities match.**
At any common arity above one, allowing a single internal eta redex in
one of the four inputs can already hide the packed solutions of any equation.

Compare two equations with the same ordered positive arities m,n, using
the same marker sequence in argument order. Recovery means that identical
closed solution sets after encoding force identical original closed solution
sets. Equality of terms is always beta conversion.

| Closed beta-normal inputs | Exactly when recovery holds |
| --- | --- |
| Unrestricted | m = n = 1 |
| Eta-free after removing all initial lambdas | m = n |
| Eta-free throughout | m = n |

An eta redex is λz.M z where z is absent from the free variables of M.
For example, λab.a b is admitted by the second row. At equal lengths and
with eta-free bodies, even inclusion transfers, for open or divergent
original candidates too. See [the boundary](research/claims/C017.md) and
[the classification](research/claims/C018.md).

**Seeing both encoded terms gives more information.** When each length is
known, a [beta left inverse](research/claims/C019.md) recovers the inputs.
If lengths are missing, codes coincide exactly up to unused trailing
prefix binders. [Appendix I](output/pdf/tlca24.pdf#page=14) explains the difference.

Take K = λab.a and J = λab.b. No closed X solves K X =β J X. That would make a constant function equal to the identity. But with K and J as markers, the encoded equation just asks whether S K =β S J. Every table S = λz.z X X passes. Replacing the second X by a fresh variable exposes the failure.

**Comparison is decidable at a common positive arity with eta-free bodies.**
[Appendix J](output/pdf/tlca24.pdf#page=15) and the
[Lean program](formal/FrontierResearch/Decision.lean#L64) compute inclusion
and equality of closed encoded solution sets from the four bodies. Checking
an individual probe still asks about beta conversion.

## One closed probe suffices

For a common positive arity and eta-free bodies, choose one closed lambda
term T before seeing either the candidate or the equation. For **every**
closed candidate X, including divergent terms,

    F X =β G X    if and only if    D(F) (T X) =β D(G) (T X).

T also preserves and reflects beta equality of candidates. So the original
set is exactly the inverse image of the encoded set under T. At arity two
and above, even fully eta-free inputs need at least one bit. For open X
a [closed probe still exists](formal/FrontierResearch/Singleton.lean#L20)
and can be chosen before the equation.

The idea is to replace each open value by a closed term that remembers
how it was formed. A single recursive program connects each record to its
value. An invariant proves that different values stay different. The
[short argument](output/pdf/tlca24.pdf#page=4) uses this to build T.
[Appendix K](output/pdf/tlca24.pdf#page=16) and
[Embedding.embedding](formal/FrontierResearch/Embedding.lean#L121)
prove the underlying lemma. [Probe.translation](formal/FrontierResearch/Translator.lean#L38)
is the exact statement.

An exact probe may have to [change the first entry](formal/FrontierResearch/Boundary.lean#L49).
At the identity, [Appendix P](output/pdf/tlca24.pdf#page=23) also shows
why closed normal forms in the second slot cannot suffice.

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

Use a common sequence of distinct closed beta-eta normal markers or [the usual Church numerals](research/claims/C020.md). The fixed-test results assume equal positive lengths. Lean now proves the [finite separation consequence](research/claims/C014.md) for every admissible marker family. The earlier fixed-test theorems take the decoder as an explicit parameter.

The results address precise readings of [Böhm’s open-ended question](research/problem.md). The proofs use classical choice for naming beta classes. The lambda programs never test equality of these names. We make no priority claim.

## Verify

Build the paper from the repository root with Tectonic.

```sh
tectonic --outdir output/pdf paper/tlca24.tex
```

The [reproduction guide](docs/reproduction.md#rebuild-the-paper) also checks
the PDF against the source and its links to Lean.

Use Python 3.11+ and Lean 4.33.1. No external Lean packages are required.

```sh
python3 scripts/check_formal.py
```

To build and replay just the single-file version, run `python3 scripts/standalone.py --check`. The [verification guide](docs/reproduction.md) covers the self-contained file, clean builds and PDF checks.

[State](STATE.md) · [Claim index](research/INDEX.md) · [Reviews](reviews/README.md) · [Evidence](results/README.md) · [Cite](CITATION.cff)
