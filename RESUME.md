# TLCA 24 · Research checkpoint

14 December 2026 · [Verified baseline](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/dda297c001881a1a4b7a307abafcfcb35c2cb41c) · [Coordination issue](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [Previous draft](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/40525eabdd809bd2810c13f47eea9e9bb7275a86)

Main is at `dda297c001881a1a4b7a307abafcfcb35c2cb41c`. The research checkout was at `dda297c001881a1a4b7a307abafcfcb35c2cb41c` when these files were selected. Use main for citations. Treat any additions below as provisional.

## Where to resume

Check the proposed root arity test against the remaining lower orders in C093. Compare C094 and C095 with the point syntax tests and complete their independent review before relying on either proof.

## Verification

Read the issue for current ownership and later checks before resuming. Run the following from a clean checkout with the pinned tools.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

The published baseline has its own checks. This snapshot has been checked for file integrity only. New files may lack imports, registration, tests or review. Confirm the relevant results independently and carry only verified changes to a fresh branch from main. Keep this file off main.

## Differences from main

- `experiments/point_syntax.py`
- `notes/2026-12-14-point-syntax.md`
- `research/claims/C094.md`
- `research/claims/C095.md`
- `tests/test_point_syntax.py`
