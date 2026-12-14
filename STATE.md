# TLCA 24 · Current results

[Paper](output/pdf/tlca24.pdf) · [Lean](formal/README.md) · [Original problem](research/problem.md) · [Index](research/INDEX.md) · [Reviews](reviews/README.md) · [Evidence](results/README.md)

[The ordered classification](research/claims/C018.md) concerns closed
beta-normal inputs with fixed positive lengths and a common source marker
sequence. Use beta conversion, including under lambdas. Distinguish the
closed solutions of the encoded equation from the terms on its two sides.

## Individual recovery

[A030](research/approaches/A030.md) · TLCA-24-point · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84).
[C068](research/claims/C068.md) proves Π⁰₂-completeness of encoded
inclusion and equality with one internal η-redex. [C069](research/claims/C069.md)
rules out eliminating the last universal block for each quadruple
separately. Recognition from X alone remains open. Work continues
on the third-block reduction under the paths reserved in the issue.

## Article and supplement

[A029](research/approaches/A029.md) · TLCA-24-article · [Issue 83](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/83).
[The article](output/pdf/tlca24.pdf) includes the proof against adaptive
termination in Section 5. [Independent readings](reviews/adaptive.md) and
[clean checks](results/adaptive.json) cover C062–C067. The
[next questions](research/PLAN.md#open-questions-after-these-results)
separate finite certificates, point recovery and sufficiency at I.
A026–A029 release their paths. Issue 83 records the final main SHA and CI.

## Totality and recognition

[A028](research/approaches/A028.md) · TLCA-24-hierarchy · [Issue 82](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/82).
[C066](research/claims/C066.md) reduces the predicate ∀i ∃k f(e,i,k) = 0 for any primitive recursive f to two problems. [C067](research/claims/C067.md) proves joint sufficiency Π⁰₂-complete. Individual recovery is Π⁰₂-hard and in Π⁰₃. Its exact level and the lower bound for a prescribed X remain separate questions.

## Certificates and the adaptive question

[A026](research/approaches/A026.md) · [Issue 79](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/79) · [C062](research/claims/C062.md) and [C063](research/claims/C063.md) prove optimality of two probes for the stated family.
[A027](research/approaches/A027.md) · TLCA-24-genuine · [Issue 78](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/78).
[C064](research/claims/C064.md) classifies solutions by divisibility.
[C065](research/claims/C065.md) rules out termination even on genuine
hidden equations at every common arity ≥ 2. See [independent readings](reviews/certificates.md).

## Existence, reuse and semidecision

Fix a common arity ≥ 2. The [short Lean guide](formal/FrontierResearch/Observations.lean)
uses the raw D of the sheet for the first three statements.

- [A022](research/approaches/A022.md) · [Issue 74](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/74).
  [C056](research/claims/C056.md) rules out bounded adaptive detection
  of existence on wholly clean inputs. [C057](research/claims/C057.md)
  excludes stopping on every total reply. [C065](research/claims/C065.md) now excludes stopping only on
  genuine equations as well.
- [A023](research/approaches/A023.md) · [Issue 75](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/75).
  [C058](research/claims/C058.md) proves exact reuse of X on all
  normal inputs iff X separates them. Equivalently X is rigid and
  does not return through a normal application.
- [A024](research/approaches/A024.md) · [Issue 76](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/76).
  [C059](research/claims/C059.md) rules out recognizing either side of
  candidate recovery. [C060](research/claims/C060.md) gives the sharp
  semidecision split for probes. [C061](research/claims/C061.md)
  records the finite verifier and the ordinary model argument.
- [A025](research/approaches/A025.md) · [Issue 77](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/77).
  [Theorems 14–16](output/pdf/tlca24.pdf#page=44) ·
  [Independent readings](reviews/observations.md) ·
  [Combined proof and paper checks](results/observations.json).

A022–A025 release their paths. [Issue 77](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/77)
records the integrated main revision and hosted checks.
[Issue 78](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/78) records the stronger result in C065.

## Work after Q006

1. [A018](research/approaches/A018.md) · [Issue 70](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/70).
   At fixed markers η-free deeds convey every closed observation.
   One free occurrence restores unrestricted recovery exactly at equal
   lengths. [Theorem 10](research/claims/C049.md).
2. [A019](research/approaches/A019.md) · [Issue 71](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/71).
   The [criterion for a single candidate](research/claims/C050.md)
   uses β-classes. At equal lengths above one, one pair hides any
   prescribed finite list of candidates with head normal forms.
   [Divergence alone does not decide recovery](research/claims/C052.md).
3. [A020](research/approaches/A020.md) · [Issue 72](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/72).
   On all pairs from a fixed clean class, probe sufficiency is
   [decidable](research/claims/C053.md) exactly when all comparisons
   at the candidate are true. On the full clean class at equal
   lengths above one it is undecidable even for η-free deeds at I.
4. [A021](research/approaches/A021.md) · [Issue 73](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/73).
   The [reading guide](formal/FrontierResearch/Reading.lean) gives
   the raw translator, [two fixed deeds](research/claims/C055.md)
   for the positive class, and both order splits.

[Independent readings](reviews/information-boundary.md) ·
[Checks](results/information-boundary.json) · [Plan](research/PLAN.md#four-milestones-after-q006).
The proof, publication and ledger paths are released. The later semidecision results above leave exact hierarchy
completeness open.

## Deed probes at the identity

[Q006](research/questions/Q006.md) has a negative answer. At every common
arity ≥ 2 and every admissible shared marker list, two η-free deeds
suffice by OR. Neither suffices alone, even for wholly η-free inputs.
[Theorem 9](output/pdf/tlca24.pdf#page=38) transfers the two probes
below. [C046](research/claims/C046.md) reproduces any closed probe on
the fixed markers. A single deed cannot in general match the program
on all closed βη-normal arguments. [C047](research/claims/C047.md)
gives the pair and its separating examples.

[Issue 68](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/68) ·
[Publication](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/69) ·
[Review](reviews/deed-probes.md) · [Checks](results/deed-probes.json).
The [A017](research/approaches/A017.md) proof, publication and ledger paths are released.

## Two probes at the identity

[Q005](research/questions/Q005.md) has a negative answer for every common
arity ≥ 2 and admissible shared markers. [Theorem 8](output/pdf/tlca24.pdf#page=35)
gives two closed probes. Either positive answer proves the original
equality. Every true equality passes at least one test. Neither probe
alone suffices, even on wholly η-free inputs. The
[marked row](research/claims/C044.md) supplies actual terms. The
[logical counterexample](research/claims/C045.md) allows any readout.

[Issue 60](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/60) ·
[Publication](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/67) ·
[Review](reviews/finite-member.md) · [Checks](results/finite-member.json).
The A016 proof, publication and ledger paths are released.

## Probe characterization

[A013](research/approaches/A013.md) characterizes a closed probe at
the identity by a [unique map](research/claims/C037.md) preserving
application and the action of abstraction arguments. This starts
at arity two. At every positive common arity and candidate, the
[family criterion](research/claims/C040.md) allows any function of
the membership bits. It works for empty and infinite families too.
[Decoding each individual value](research/claims/C041.md) is weaker.

The [two internal readings](reviews/character.md) and
[clean checks](results/README.md) cover C037–C041. The probe proof,
ledger and publication paths for A013 are released. No decision
procedure for arbitrary probes is claimed.

## Additional results under different assumptions

[Fixed parameters under β](research/claims/C042.md) allow a free head to
force the first reading. Even wholly η-free inputs can lose information
at equal lengths above one. One fresh name restores the equal-length result.

[Closed inputs under βη](research/claims/C043.md) give recovery exactly at
equal positive lengths counted before contraction. The inclusion test
works at a common length. Only the separate fixed-first example assumes
the existence of a closed ω-incompleteness pair.

[Integration record](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/66) ·
[Internal review](reviews/variants.md) · [Checks](results/README.md#two-variants)

## Working paper for human review

The [current article](output/pdf/tlca24.pdf) and two earlier papers
share a [standalone LaTeX package](output/latex/tlca24-source.zip).
See the [edition review](reviews/typesetting.md) and
[rebuild checks](results/README.md).
The article cites six proof revisions. The two companions each retain
their own revision. The original question is unchanged.

[A012](research/approaches/A012.md) records the integration and branch audit.
The [LaTeX](paper/tlca24.tex) and [reading copy](output/pdf/tlca24.pdf)
match. [Earlier readings](reviews/publication.md) and
[clean verification](results/README.md) cover the earlier publication.
The proof, paper and evidence paths are released. The independent
readings were AI-assisted. Human review and any priority assessment
remain separate.

## Uniform finite probes

[A011](research/approaches/A011.md) gives an exact change of argument.
Fix a positive length and common admissible markers. On clean bodies,
[C035](research/claims/C035.md) gives one closed T, injective on closed
beta classes, such that every original set is the inverse image under T
of its corresponding encoded set. The closed candidate and both inputs
can all be chosen after T. [C034](research/claims/C034.md) is the
underlying embedding at each fixed scope of free variables.

[C033](research/claims/C033.md) also gives an exact closed probe at
every open candidate, chosen before either body. One bit is optimal
from arity two. [C024](research/claims/C024.md) explains why a finite
list at I needs a nonabsorbing second reading of infinite order.

The [independent readings](reviews/probes.md) and [clean replay](results/probes.json) cover A011. The [constant-table example](research/claims/C036.md) shows that the necessary conditions together do not characterize sufficient probes.

## Effective comparison

[A010](research/approaches/A010.md) has an executable comparison for
closed beta-normal inputs with eta-free bodies, the same positive arity
and shared markers. [C021](research/claims/C021.md) records the syntax.
[C022](research/claims/C022.md) merges forced equalities and realizes a
separating model. [C023](research/claims/C023.md) proves that the Boolean
answers decide inclusion and equality of the closed encoded solution sets.
The [readings](reviews/decision.md) and [checks](results/decision-portable.json)
are complete. A010 releases its paths. A011 addresses the stronger order of quantifiers.

## Sharp boundary and decoding

[A009](research/approaches/A009.md) passed [independent readings](reviews/sharp-boundary.md) and
[clean replay](results/sharp-boundary.json). The first milestone releases
all implementation paths. [Issue 30](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/30)
asks whether inclusion can be decided from the four clean bodies.

- [C017](research/claims/C017.md) weakens eta freedom to the bodies and
  counts a solitary redex in the whole universal loss example.
- [C018](research/claims/C018.md) classifies both orders of every positive
  arity pair. Unequal lengths lose recovery even on eta-free inputs.
- [C019](research/claims/C019.md) decodes terms at known lengths and
  proves that only unused trailing binders explain collisions.
- [C020](research/claims/C020.md) covers the standard positive Church numerals.

## Eta-free inputs

[Q002](research/questions/Q002.md) is resolved. At arity two, and at every positive arity, inclusion of the closed encoded solution sets implies inclusion of the original solution sets. Apply this twice to obtain equality. [C016](research/claims/C016.md) covers all candidates for the original equation, even open or divergent ones.

For two slots, substitute a candidate X for the first variable and keep the second variable fresh. Apply [C015](research/claims/C015.md) to all four bodies. It replaces this open assignment by a closed pair preserving every equality and inequality among the results. [C014](research/claims/C014.md) supplies a closed decoder to read that pair. The same method works with any finite list of bodies and any number of fresh variables.

In this earlier argument the probe can depend on the bodies and X. [C013](research/claims/C013.md) and [mustMove](formal/FrontierResearch/Boundary.lean#L49) show that slot one sometimes has to change. [C012](research/claims/C012.md) alone separates different bodies but need not preserve a true equality at the same time. The proof uses classical choice and gives no algorithm for testing beta equality.

## General beta normal inputs

- [Q001](research/questions/Q001.md) is resolved. [C005](research/claims/C005.md) proves recovery from all closed answers exactly at arity one. [C011](research/claims/C011.md) hides the packed solutions of an arbitrary equation against the empty set at every higher arity. The common encoded set may depend on the submitted equation. [C006](research/claims/C006.md) and [C007](research/claims/C007.md) supply the closed witness and its enumeration.
- For tests chosen before seeing the inputs, [C008](research/claims/C008.md) uses one free occurrence. [C009](research/claims/C009.md) needs one fixed closed test when both residuals normalize or two when just one is known to normalize. [C010](research/claims/C010.md) proves the two-test bound is sharp in the worst case above arity one. The decoder parameter of these results can now be discharged in Lean by [Observe.decoder](formal/FrontierResearch/Decoder.lean#L144).
- [C001](research/claims/C001.md) gives the generic criterion. [C002](research/claims/C002.md) concerns normalization, injectivity and arity limitations. [C003](research/claims/C003.md) and [C004](research/claims/C004.md) use proof lengths.

## Scope and integration

Böhm's sheet is open-ended. The results answer the specified questions about solution sets. They do not prescribe a unique reading of the original question.

[A008](research/approaches/A008.md) records the proof. [Issue 16](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/16) records the answer and [issue 24](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/24) records the integrated revision, hosted checks and release. The v1.1.0 claims were released at handoff. See the [decision log](research/PLAN.md) for earlier milestones and [issue 20](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/20) for version 1.0.0.
