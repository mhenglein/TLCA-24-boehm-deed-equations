# TLCA 24 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/9b76f497d4d82c79d28967f2d6ac405a56a853f3) · [Research issue](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [Previous snapshot](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/2a8727afce1f02844b8fcd98e640b9ae1df019a3)

Main includes the verified work through `54dc257e10a93381767ebbc171880a855ef5715d` and supersedes the earlier draft for those results. This snapshot uses research revision `0f7055bb8c03fef35fc31eb11ae367f1a19fbe35`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Rebuild the Point modules and check periodic switching against the experiments before testing shared arguments. The complexity of individual recovery remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `STATE.md`
- `experiments/point_periods.py`
- `formal/FrontierResearch.lean`
- `formal/FrontierResearch/Hierarchy/PointListening.lean`
- `formal/FrontierResearch/Hierarchy/PointOrbit.lean`
- `formal/FrontierResearch/Hierarchy/PointPeriodic.lean`
- `formal/FrontierResearch/Hierarchy/PointPlayback.lean`
- `formal/FrontierResearch/Hierarchy/PointReverse.lean`
- `formal/FrontierResearch/Hierarchy/PointRotor.lean`
- `formal/FrontierResearch/Hierarchy/PointSignal.lean`
- `formal/FrontierResearch/Hierarchy/PointSleeve.lean`
- `formal/FrontierResearch/Hierarchy/PointSound.lean`
- `formal/README.md`
- `formal/audit.json`
- `notes/2026-12-14-point-periods.md`
- `notes/2026-12-14-point-sharing.md`
- `research/INDEX.md`
- `research/PLAN.md`
- `research/approaches/A030.md`
- `research/claims/C123.md`
- `research/claims/C124.md`
- `research/claims/C125.md`
- `research/questions/Q008.md`
- `research/registry.json`
- `reviews/point-periods.md`
- `tests/test_point_periods.py`
