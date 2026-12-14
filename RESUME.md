# TLCA 24 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/2b66f3f686884acb6304996266b60e90982ea18a) · [Research issue](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [Previous snapshot](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/4f7f8521611babe3be486eff605b124ffb94e102)

Main includes the verified work through `54d0b00471fd858661c5713b5ac1213975ed3e70` and supersedes the earlier draft for those results. This snapshot uses research revision `54d0b00471fd858661c5713b5ac1213975ed3e70`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Check whether the application tests force overlap for the same chosen substitution. Replay the new examples and distinguish ordinary arguments from kernel-checked claims. Individual recovery remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Shared inventories and release notes may still need updating. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `notes/2026-12-14-point-calls.md`
- `notes/2026-12-14-point-overlap.md`
- `research/claims/C154.md`
- `research/claims/C155.md`
- `research/claims/C156.md`
- `tests/test_point_calls.py`
