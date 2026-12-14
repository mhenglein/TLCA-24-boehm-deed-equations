# TLCA 24 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/776290cba12c3d5b884b74a00a8853bc2ce9ae50) · [Research issue](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [Previous snapshot](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/2e2d8213901d34afc035b632c21bd5768a51f361)

Main includes the verified work through `b48848b1915295b2aec025a736961200d1ddaee0` and supersedes the earlier draft for those results. This snapshot uses research revision `b48848b1915295b2aec025a736961200d1ddaee0` and selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Main includes C102 and the ordinary arguments for C103 and C104. Test which parts of a free variable must persist to witness disagreement in the non-erasing case. Exact complexity for individual recovery remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `notes/2026-12-14-point-persistence.md`
