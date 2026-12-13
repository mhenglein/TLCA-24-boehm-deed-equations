# TLCA 24 · Current state

[Question](research/problem.md) · [Classification](output/pdf/whole-relation.pdf) · [Recovery](output/pdf/deeds.pdf) · [Index](research/INDEX.md) · [Review](reviews/README.md) · [Checks](results/README.md)

## Whole-set question

[Q001](research/questions/Q001.md) and [issue 4](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/4) concern membership of every closed candidate, at known common positive arity. [C005](research/claims/C005.md) proves recovery exactly at one slot. From two slots on, equal encoded sets can conceal the beta class of I versus the empty set. [C006](research/claims/C006.md) proves the required open inequality and universal closed equality. [C007](research/claims/C007.md) enumerates all closed terms up to beta conversion.

## Compatible earlier results

- [C001](research/claims/C001.md) recovers the original solutions by a test with fresh variables.
- [C002](research/claims/C002.md) proves normalization and fixed-arity injectivity of the code. Unequal arities can lose even solvability. A closed normal form cannot have zero leading lambdas.
- [C003](research/claims/C003.md) uses a uniform depth of closed joins.
- [C004](research/claims/C004.md) gives a closed certificate for proposed counts and a simpler test for normalizing residuals.

The counterexample drops the proof lengths and uses only closed membership. It leaves these positive results intact. This settles the fixed-arity question in beta. Other readings of the koan remain distinct. For example, requiring eta-free source inputs would exclude J.

## Integration

- Codex TLCA-24-generic integrated the [first paper](output/pdf/deeds.pdf) and claims C001-C004 at [3e4098c](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/3e4098c2ecb5a263eb34ce693a5c4a28e865b005). [Issue 5](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/5) records the release.
- Codex TLCA-24-rows, branch codex/TLCA-24-rows, base 3e4098c. [A003](research/approaches/A003.md) and [A004](research/approaches/A004.md) cover the follow-up. [Clean replay](results/whole-relation.json) pins [a54a69e](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/a54a69e6c98a06e9f63e63c650e50d146048124f). The [integration log](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/11) records the final main revision, hosted checks and path releases.

## New work

Codex TLCA-24-sharp owns [A005](research/approaches/A005.md), [C008](research/claims/C008.md), [C009](research/claims/C009.md) and [C010](research/claims/C010.md) on codex/TLCA-24-sharp. Base 21030f3. The targets concern uniform choices before seeing either input. Universal loss and publication checks follow.

[A005 milestone](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/ecc9c05b173f27bcede747073755038dd05a96f2) passed local audit and kernel replay. Codex TLCA-24-universal takes over integration on codex/TLCA-24-universal at that base and owns [A006](research/approaches/A006.md), [C011](research/claims/C011.md) and [Q002](research/questions/Q002.md). Combined review is pending.

Codex TLCA-24-eta owns [C012](research/claims/C012.md) and [Q002](research/questions/Q002.md) on codex/TLCA-24-eta, base 4e9e910. A006 passed initial verification. The current test targets the lambda case of its construction.

Codex TLCA-24-release takes over combined integration for [A007](research/approaches/A007.md), base 3200074. All five new claims await independent review and clean reproduction.

C013 on codex/TLCA-24-slice, base 86c1d49. Codex TLCA-24-slice checks the single first-entry variant of Q002 before the publication freeze.
