# TLCA 24 · Sharp recovery and loss in deed equations

[Read the paper (PDF)](output/pdf/tlca24.pdf) · [Editable LaTeX](paper/tlca24.tex) · [Download all sources (ZIP)](https://raw.githubusercontent.com/mhenglein/TLCA-24-boehm-deed-equations/main/output/latex/tlca24-source.zip) · [Lean proof](formal/FrontierResearch.lean) · [Verification](docs/reproduction.md)

**[Böhm’s question](https://tlca.di.unito.it/opltlca/problem24.pdf).** What can the solutions of the encoded equation D(F) S =β D(G) S tell us about the solutions of F X =β G X?

**Answer for closed solution sets.** Fix the ordered positive arities and shared [admissible markers](formal/FrontierResearch/Normal.lean#L21). Take closed beta-normal inputs. With no further restriction, the entire encoded solution set determines the original set exactly when both arities are one. If the bodies have no eta redexes, recovery holds exactly when the arities match.

**What this work adds.** At equal arities one fixed translator turns each closed candidate into an exact closed test on the restricted class. At arity two and above, even one internal eta redex can hide the solutions of an arbitrary equation. [See the classification](research/claims/C018.md).

**Does Simple suffice at a fixed candidate?** No. One closed X passes every
[Simple test](research/claims/C080.md). For each common arity ≥ 2, two
equations have identical closed encoded solution sets but opposite original
answers at that X. This holds for every shared admissible marker list under
β alone. All four inputs use every prefix variable. The first pair is η-free
and the second has one internal η-redex per side. The exact complexity of
individual recovery remains [open](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84).

[Ordinary proof](research/claims/C204.md) · [Lean theorem](formal/FrontierResearch/SimpleGeneral/Answer.lean#L29) · [Question and history](research/questions/Q008.md) · [Internal review](reviews/simple-general.md) · [Reproduction](notes/2026-12-15-simple-general.md#reproduction)

[Four-site equations](notes/2026-12-15-simple81.md) admit one deed per closed X that recovers its answer throughout the family. With common arity at least two, shared admissible markers and β alone, [Lean proves](formal/FrontierResearch/Simple81/Exact.lean#L57) that either inclusion against 0001 forces the same vector at arbitrary finite expansion depths. In the [81-vector table](results/simple81.json), all 80 alternatives fail both inclusions. The [reduction from other inputs](research/claims/C095.md) uses a written argument.

[One open law with unequal numbers of arguments](research/claims/C186.md) admits a transfer for closed Simple solutions when the arguments are neutral β-normal terms on the external parameters. The [proof](reviews/point-tails.md) is written. Lean verifies a [separate reversible construction](research/claims/C173.md).

[Equality of encoded solution sets with one fixed equation](research/claims/C164.md) is Π⁰₂-complete at every positive common arity under the stated syntax and marker assumptions. Lean checks the reduction. The complexity argument is on paper.

A [written argument](research/claims/C188.md) combines several laws when their parameters can be recovered and the projected data change by permutations from one finite group with an exact test on its tables. [Two three-field laws](research/claims/C197.md) show where this method fails. See the [earlier investigation](notes/2026-12-14-point-handoff.md).

[One deed decides all common consequences of finite shared continuation laws](research/claims/C147.md). The [induction criterion](research/claims/C152.md) works at any finite expansion depth. A [further extension](research/claims/C153.md) allows normal unary arguments under the stated guard hypotheses.

[Finite systems of normal equations and inequations](research/claims/C136.md) are decidable on rigid readings. The [review](reviews/point-stock.md) separates the formal and ordinary arguments. The [existence of a finite retaining family](research/claims/C144.md) is Σ⁰₃-complete under the stated assumptions. This is an ordinary proof.

[One rigid output](research/claims/C130.md) records equality at each numeral for two arbitrary programs, including open terms. The [review](reviews/point-binary.md) distinguishes the Lean theorem from the extension to enumerable systems of laws.

[One β-equation](research/claims/C119.md) expresses agreement at some numeral for two arbitrary open terms. The [review](reviews/point-countable.md) separates the Lean proof from its applications.

[Repeated generation](research/claims/C111.md) is Π⁰₂-complete and [persistence of all frozen terms](research/claims/C112.md) is Π⁰₃-complete even among recoverable candidates. Both are ordinary proofs. [Scope and review](reviews/point-extensionality.md)

[Common consequences of fixed-head erasures](research/claims/C103.md) are decidable under the stated independence conditions. Even a finite list of these laws [still admits the full recovery problem](research/claims/C104.md). Both are ordinary proofs using the [checked erasure argument](research/claims/C102.md).

**A limit on typed probes.** At each arity from two up, [one recoverable candidate](research/claims/C097.md) requires a first reading outside both typed classes for a particular pair of equations. [Proof and review](reviews/point-untyped.md)

**Can adaptive probes decide existence?** No. At each common arity ≥ 2, take one fixed unsolvable equation. For every finite run on it, some equation with a unique solution up to β gives the same replies. The two equations share their left side. All inputs can be wholly η-free and use every binder in the prefix. The strategy need only stop on genuine equations. [Proof](research/claims/C065.md) · [Lean](formal/FrontierResearch/Certificate/Genuine.lean#L45) · [Issue 78](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/78).

Some negative instances do admit finite certificates. For b against any clean neutral P in the preceding variables, [two η-free deeds suffice and one probe cannot](research/claims/C063.md). The classification of all negatives with finite certificates remains open.

**How hard is it to check a probe?** When both the candidate and the probe are given, sufficiency is [Π⁰₂-complete](research/claims/C067.md) at each common arity ≥ 2. [One fixed candidate with decidable original bits](research/claims/C122.md) already gives this hardness. Recovering one candidate’s answer from the whole set on unrestricted inputs is Π⁰₂-hard and in Π⁰₃. [The same candidates work at every common arity ≥ 2](research/claims/C072.md). The exact level remains open, as does the corresponding lower bound for probe sufficiency at a fixed identity candidate. A [necessary rule on normal equations](research/claims/C080.md) is [Π⁰₂-complete](research/claims/C081.md). It is [strictly weaker than recovery](formal/FrontierResearch/SimpleGeneral/Answer.lean#L60).

**How hard is it to compare two encoded sets?** With no internal η-redex, inclusion and equality are [decidable](research/claims/C023.md). At every common positive arity, including one, [a single redex makes both Π⁰₂-complete](research/claims/C164.md), even with a shared left side. With one equation fixed, equality needs two redexes for this hardness. At arity ≥ 2 [checking one proposed failure of recovery](research/claims/C165.md) can be Π⁰₂-complete even with the candidate and the true equation fixed.

**Can the first marker always be sent to X?** [No](research/claims/C071.md). One closed X admits a single exact η-free deed at every common arity ≥ 2. Yet even all closed probes sending the first marker to X up to β can miss an answer. Recovery with this restriction is [Π⁰₃-complete](research/claims/C084.md), even among candidates that admit an exact deed when the restriction is lifted.

**Scope and credit.** This AI-assisted working paper follows [Barendregt’s Coda, p. 27](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27). It builds on finite separation by Böhm and coauthors, Plotkin’s ω-incompleteness result, work of Statman and Barendregt and Scott’s undecidability theorem. [Sources and prior work](sources/README.md) give exact dependencies. The original question is open-ended. We make no claim of priority or of covering every interpretation. An open input gives an open code. At arity zero there is no closed beta-normal input. Human review remains open.

The article occupies pages 1–10. Jump to the [classification](output/pdf/tlca24.pdf#page=2), [adaptive proof](output/pdf/tlca24.pdf#page=7), [technical supplement](output/pdf/tlca24.pdf#page=10), [two-test optimum](output/pdf/tlca24.pdf#page=45) or [complexity bounds](output/pdf/tlca24.pdf#page=49).

## How to read the result

For F = λx₁…xₘ.P, put D(F) = λs.F (s c₁) … (s cₘ). Use distinct closed beta-eta normal markers or [positive Church numerals](research/claims/C020.md) in the same order. Equality is unrestricted beta conversion. The restriction on P excludes λz.M z when z is absent from M. It allows an eta redex in the removed prefix.

At a common arity, choose a closed term T before seeing F, G or X. For all such restricted inputs and every closed X, even a divergent one,

    F X =β G X    if and only if    D(F) (T X) =β D(G) (T X).

[Theorem 3](output/pdf/tlca24.pdf#page=2) and [Probe.translation](formal/FrontierResearch/Translator.lean#L38) also show that T preserves and reflects beta equality. For an open X, a [closed probe](formal/FrontierResearch/Singleton.lean#L20) can still be chosen before the equation.

| What the observer has | What follows |
| --- | --- |
| One encoded solution | It can pass even when the original has no solution. See the [example with K and J](output/pdf/tlca24.pdf#page=3). |
| All closed answers on unrestricted inputs | At any common arity above one the [loss construction](formal/FrontierResearch/Universal.lean#L195) can hide every packed solution against the empty set. |
| Four clean bodies at equal arity | [Lean decides inclusion and equality](formal/README.md#run-the-inclusion-test) of the encoded sets. An individual test still asks about beta conversion. |
| Both encoded terms and their lengths | A [left inverse](research/claims/C019.md) recovers both inputs. Missing lengths allow unused trailing binders. |

[Fixed tests with normalization promises](output/pdf/tlca24.pdf#page=2) · [Limits on probes](output/pdf/tlca24.pdf#page=31) · [Family criterion](formal/FrontierResearch/ProbeFamily.lean#L31) · [Proof guide](formal/README.md) · [Original scope](research/problem.md)

## Reuse and recognition

At fixed markers, [η-free deeds preserve all closed answers](output/pdf/tlca24.pdf#page=40).
One free occurrence restores recovery at equal arities. For a single X,
[Theorems 11–12](output/pdf/tlca24.pdf#page=41) give the exact criterion
and explain why divergence alone does not decide recovery.

At a common arity ≥ 2 on all β-normal inputs, **X can serve as its own
probe exactly when applying inputs to X keeps all distinct inputs apart**.
Ω works. A rigid term W satisfying W =β W I fails.
[Theorem 15](output/pdf/tlca24.pdf#page=46) · [Lean](formal/FrontierResearch/Reuse/Answer.lean#L74).

A program cannot recognize even one side of individual recovery. On the
clean classes, recognizing sufficient probes also fails. Recognizing
insufficiency works exactly when X separates the allowed inputs.
At I neither side works. [Theorem 16](output/pdf/tlca24.pdf#page=47) ·
[Lean and executable example](formal/README.md#existence-reuse-and-recognition).

## Single probes and families on clean inputs

**Which tests work?** [Theorems 5–7](output/pdf/tlca24.pdf#page=32) characterize every single probe and every indexed family on the clean fragments at a fixed candidate and common positive arity. At the identity and arity two or more, one probe works exactly when its readings give a faithful map on terms that respects slots, application and abstraction arguments. Distinguishing every clean body can still give the wrong equality bit. The bodies `y` and `a(a y)` differ as syntax but agree when `a` is the identity.

**Must one member work alone?** No. At the identity and every common arity above one, two eta-free deeds can recover the answer by OR. Neither alone suffices, even on wholly eta-free inputs. The [four examples](output/pdf/tlca24.pdf#page=35) for [closed probes](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/60) still work because a deed can [match any closed probe on the fixed markers](research/claims/C046.md). [Theorem 9](output/pdf/tlca24.pdf#page=38) · [Lean proof](formal/FrontierResearch/DeedProbe/Answer.lean#L38) · [Issue 68](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/68).

## Two separate variants

- With [fixed free parameters under β](notes/open-inputs.md), even η-free
  inputs can lose information at every common length above one. Allowing
  one fresh name in probes restores every diagonal. The [full table](research/claims/C042.md)
  includes length zero. Open wrappers fall outside the closed deeds.
- With [closed inputs under βη](notes/beta-eta.md), recovery works exactly
  at equal positive lengths, even with internal η redexes. Count the
  given prefixes before contraction. See the [scope of the Lean proof](research/claims/C043.md).

These results extend the [checked library](formal/README.md#two-variants).
The main manuscript treats β equality on closed inputs. The historical companions keep their original proof revisions.

## Reproduce

For the paper alone, unzip the [source package](output/latex/tlca24-source.zip) and run `tectonic tlca24.tex`. Each historical companion also builds independently.

For the full check, use a full clone with Python 3.11+, Lean 4.33.1 with Lake, Tectonic and Poppler. The Lean proof needs no external packages.

```sh
out=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-24-check.XXXXXX")
python3 scripts/reproduce.py --formal --output "$out/check"
python3 scripts/standalone.py --check
python3 scripts/check_paper.py --pinned --rebuild
```

[Current receipt](results/adaptive.json) · [Independent readings](reviews/adaptive.md) · [Clean checkout and PDF checks](docs/reproduction.md) · [External review guide](docs/external-review.md) · [Claims](research/INDEX.md) · [State](STATE.md) · [Reviews](reviews/README.md) · [Evidence](results/README.md) · [Cite](CITATION.cff)
