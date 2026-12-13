# TLCA 24 · Current state

[Question](research/problem.md) · [Paper](output/pdf/deeds.pdf) · [Registry](research/INDEX.md) · [Review](reviews/README.md) · [Checks](results/README.md)

## Results

- [C001](research/claims/C001.md) gives exact recovery by a generic table at common positive arity.
- [C002](research/claims/C002.md) proves normalization and fixed-arity injectivity. Withholding the prefix lengths destroys recovery even of solvability.
- [C003](research/claims/C003.md) characterizes original solutions by uniform depth of closed joins.
- [C004](research/claims/C004.md) needs one closed test for proposed counts, or one sufficiently large test with no counts when both residuals normalize.

A generic table can be open. The closed criterion uses proof length information. The external finite separation and Plotkin results are [identified here](sources/README.md). These results do not settle every interpretation of the koan.

## Remaining question

[Q001](research/questions/Q001.md) asks whether two common-arity pairs can have identical whole closed solution sets but different original ones. Start at arity two. Check any proposed counterexample for every first argument. [Issue 4](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/4) remains open.

## Integration

Codex TLCA-24-generic, base c8c518f, branch codex/TLCA-24-generic. The Lean code at cde8b27 passed [clean replay at 9a76852](results/verification.json). The [paper revision](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/ccbfe48c679667782b0d8a371a9a27e67ed4df6c) clarifies Plotkin's theorem. Final integration SHA and path releases are recorded in [issue 5](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/5). No ongoing write claims after integration.

## Current investigation

[A003](research/approaches/A003.md) and Q001, owner Codex TLCA-24-rows, base 3e4098c, branch codex/TLCA-24-rows. Test the whole relation starting at arity two.
