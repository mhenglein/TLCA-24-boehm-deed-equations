# Research plan

This plan records priorities, not assignments. Current ownership belongs in
`STATE.md` and `research/registry.json`.

## Priority order

1. Make the exact problem and notation unambiguous.
2. Map existing results and their hypotheses.
3. Run the cheapest falsification tests for the most important assumptions.
4. Develop one end-to-end route with named obligations.
5. Obtain independent mathematical review and selective formal checks.
6. Reproduce the accepted evidence from a clean clone.

## Route template

For each route, record:

- `Axxx` and the exact target.
- Why this route could answer the problem.
- The next obligation that would distinguish it from alternatives.
- Dependencies on `Cxxx`, `Exxx`, or `Qxxx` records.
- A bound, resource limit, or stopping condition.
- What result would make the route `completed`, `blocked`, or `abandoned`.

## Decision log

| Date | Decision | Evidence | Consequence |
|---|---|---|---|
| 2026-12-13 | Compress the test and remove height bounds, then test optimality. | [A005](approaches/A005.md) | Compare arbitrary original equations with the empty set. |
| 2026-12-13 | Retain all prefix arguments and encode an arbitrary equation via a pair. | [A006](approaches/A006.md) | Test eta-free inputs separately. |
| 2026-12-13 | Separate eta-free normal forms by one tuple of abstractions. | [C012](claims/C012.md) | Check what is left of Q002. |
| 2026-12-13 | Consolidate and review all statements and pin a single checked version. | [A007](approaches/A007.md) | Verify clean reproduction and hosted release. |
| 2026-12-13 | Put both programs in the candidate instead of a controller in the input. | [C013](claims/C013.md) | Separate fixed first-entry failure from Q002. |
