# Independent readings of the deed restriction

13 December 2026 · [Q006](../research/questions/Q006.md) · [Proof](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/7002256eebedf77916dcdc6ef37d0d2828de2d23) · [Reviewed edition](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/a2ad1926b7095bbad909a40246752b2fd90794af) · [Evidence](../results/deed-probes.json)

Three separate read-only AI readers checked the manuscript, Lean
statements and prior sources. These are internal checks. External
peer review and human assessment of priority remain open.

## Reconstruction from the manuscript alone

The mathematical reader started with [the question](https://tlca.di.unito.it/opltlca/problem24.pdf)
and the article, without consulting Lean or earlier reviews. The
reader reconstructed Theorem 9 and Lemma 11, using Theorem 8 for the
existence of the marked programs. See the [earlier reading](finite-member.md)
for the construction behind Theorem 8.

- The rows 11, 01, 10 and 00 survive restoration of the prefix, even
  at arity two. A positive bit implies a true comparison. When both
  marks disagree, the bodies are the two distinct parameters. Opening
  the residual binders gives I and a free variable. Thus every true
  equation passes at least one test. The rows 01 and 10 each collide
  with 00 in one coordinate and distinguish the two probes.
- The reader counted p+k−r arguments after replacing the r prefix
  variables of a marker by T(2k). The head takes 2k−(p+k−r)
  identities before it returns I. The unused identities are harmless.
- Compiling under a fresh guard gives a normal L with L I =β S.
  The head z in λz.z A L I z blocks the last possible η-redex.
  Applying the term to c produces S c. The same A works for both
  programs, so congruence transfers the two bits separately.
- On all closed βη-normal arguments this simulation would fail for
  the constant-Ω program. A deed with q arguments returns I on T(q).

The verdict was sound on the stated domain. The reader asked to state
the common choice of A, the maximal prefix and explicit bound, the exact
input domain and the use of a free variable more directly. The
[revision](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/compare/4712f471de8a72f09e0d5cc24812548a500fd9a2...a2ad1926b7095bbad909a40246752b2fd90794af)
does so. It keeps the height bound as a sufficient choice to match
Lean. The integrator checked all three affected pages (31, 34, 35).
The limit remains next to the proof. No change in theorem scope.

## Separate source and Lean reading

The formal reader compared the problem and Coda with the definitions
and proof sources through [7002256](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/7002256eebedf77916dcdc6ef37d0d2828de2d23).
The reader checked the following points independently of the paper.

1. [Deed](../formal/FrontierResearch/Normal.lean#L14) demands closedness,
   one leading abstraction and a neutral normal body. The witnesses
   also have no η-redexes. The equality of readings uses β alone.
2. [common](../formal/FrontierResearch/DeedProbe/Reset.lean#L104) and
   [simulation](../formal/FrontierResearch/DeedProbe/Answer.lean#L12)
   choose the list before the program. Width and prefix depth may
   differ between markers. The program must be closed. The mixed
   control permits an η-redex in an auxiliary marker.
3. [Witnesses](../formal/FrontierResearch/DeedProbe/Pair.lean#L21)
   retains the two mark laws, β-distinctness and both domains for
   the same pair. The [readout definition](../formal/FrontierResearch/ProbeLimits.lean#L455)
   compares any two equations agreeing on all listed bits. A
   collision therefore excludes even a noncomputable readout.
4. [answer](../formal/FrontierResearch/DeedProbe/Answer.lean#L38)
   negates the universal member claim separately for each domain
   at every n+2 and each admissible list. [noUniformDeed](../formal/FrontierResearch/DeedProbe/Answer.lean#L55)
   concerns one fixed program on every safe argument, a different
   quantifier order.

The reader accepted the refutation and flagged the pending ledger
update. A017 and Q006 now point to C046 and C047. Both readers
reported no unresolved mathematical objection. The integrator
performed the builds, axiom comparison and kernel replays separately.

## Prior sources

A third reader traced the common reduction to I to [Barendregt
1973](https://doi.org/10.2307/2273041), Corollary 2.14 on pp. 444–445.
Corollary 2.15 uses this to simulate K on a finite domain. The
integrator checked the statements and page boundary and added the
credit to Lemma 11 and the [source notes](../sources/README.md#deeds-as-probes-13-december-2026).
The simultaneous reduction to I is prior work. The explicit argument
list, guarded compilation and transfer to the marked pair are proved
here. This limited search cannot establish priority or settle every
reading of Böhm's question.
