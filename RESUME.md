# Draft · TLCA 24 · Individual recovery with a fixed reading

14 Dec 2026, 13:28 UTC · [Coordination issue #84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [Published results](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/main)

**Work in progress.** The last reviewed research commit is `dda297c001881a1a4b7a307abafcfcb35c2cb41c`. This snapshot uses `dda297c001881a1a4b7a307abafcfcb35c2cb41c` plus the working changes listed below, if any. Treat all additions as provisional. Use the published results for citations.

## Where to resume

Read reviews/point-spines.md and the point-syntax experiment. Test the lower-order cases left by the common-head reduction. Distinguish a necessary condition from a decision procedure on all normal inputs.

Read the latest issue comments and check ownership before editing. Compare with the latest main branch and any subsequent drafts. Work on a fresh branch. Carry forward only the intended changes.

## Verification

Run from the repository root with the project's pinned toolchain.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

These are the starting checks. Include any new modules in the relevant audit and replay them before publication. Verify the exact theorem hypotheses, record independent review and update the issue with evidence and limitations. A successful test of the base does not validate unfinished additions.

## Snapshot contents

The following files differ from the last reviewed research commit. Some modules may be incomplete or missing imports, audit entries or tests.

- `experiments/point_syntax.py`
- `notes/2026-12-14-point-syntax.md`
- `tests/test_point_syntax.py`
