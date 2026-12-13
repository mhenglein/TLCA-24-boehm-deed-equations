# TLCA 24 · Current results

[Paper](output/pdf/tlca24.pdf) · [Lean](formal/README.md) · [Original problem](research/problem.md) · [Index](research/INDEX.md) · [Reviews](reviews/README.md) · [Evidence](results/README.md)

Use closed beta normal inputs of a fixed common positive arity, a shared list of distinct closed beta-eta normal markers and beta conversion. A closed probe solves a deed equation if applying both encoded terms to that probe gives beta equal results.

## Active investigation

[A009](research/approaches/A009.md) tests the single internal eta redex, unequal arities, exact decoding and Church numerals. The integrator owns the ledger, marker interface, compiler and review. Separate workers own Arities and Inverse.

## Eta-free inputs

[Q002](research/questions/Q002.md) is resolved. At arity two, and at every positive arity, inclusion of the closed encoded solution sets implies inclusion of the original solution sets. Apply this twice to obtain equality. [C016](research/claims/C016.md) covers all candidates for the original equation, even open or divergent ones.

For two slots, substitute a candidate X for the first variable and keep the second variable fresh. Apply [C015](research/claims/C015.md) to all four bodies. It replaces this open assignment by a closed pair preserving every equality and inequality among the results. [C014](research/claims/C014.md) supplies a closed decoder to read that pair. The same method works with any finite list of bodies and any number of fresh variables.

The probe can depend on the bodies and X. [C013](research/claims/C013.md) and [mustMove](formal/FrontierResearch/Boundary.lean#L49) show that slot one sometimes has to change. [C012](research/claims/C012.md) alone separates different bodies but need not preserve a true equality at the same time. The proof uses classical choice and gives no algorithm for testing beta equality.

## General beta normal inputs

- [Q001](research/questions/Q001.md) is resolved. [C005](research/claims/C005.md) proves recovery from all closed answers exactly at arity one. [C011](research/claims/C011.md) hides the packed solutions of an arbitrary equation against the empty set at every higher arity. The common encoded set may depend on the submitted equation. [C006](research/claims/C006.md) and [C007](research/claims/C007.md) supply the closed witness and its enumeration.
- For tests chosen before seeing the inputs, [C008](research/claims/C008.md) uses one free occurrence. [C009](research/claims/C009.md) needs one fixed closed test when both residuals normalize or two when just one is known to normalize. [C010](research/claims/C010.md) proves the two-test bound is sharp in the worst case above arity one. The decoder parameter of these results can now be discharged in Lean by [Observe.decoder](formal/FrontierResearch/Decoder.lean#L144).
- [C001](research/claims/C001.md) gives the generic criterion. [C002](research/claims/C002.md) concerns normalization, injectivity and arity limitations. [C003](research/claims/C003.md) and [C004](research/claims/C004.md) use proof lengths.

## Scope and integration

Böhm's sheet is open-ended. The results answer the specified questions about solution sets. They do not prescribe a unique reading of the original question.

[A008](research/approaches/A008.md) records the proof. [Issue 16](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/16) records the answer and [issue 24](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/24) records the integrated revision, hosted checks and release. The v1.1.0 claims were released at handoff. See the [decision log](research/PLAN.md) for earlier milestones and [issue 20](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/20) for version 1.0.0.
