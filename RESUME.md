# TLCA 24 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/dce9862743e2acd4331b63dfa2faa7c0e7a5c75d) · [Research issue](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [Previous snapshot](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/b4891c1be45b6c601b15f20a8e187bf038aced67)

Main includes the verified work through `f85f88a98b9c1d1375aa9f0b4fbebe526b8e4281` and supersedes the earlier draft for those results. This snapshot uses research revision `f85f88a98b9c1d1375aa9f0b4fbebe526b8e4281`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Test the limits of normal comparisons on finite lists of rigid terms. Validate the stock of fresh probes and the proposed diagonal avoidance argument, then rerun the formal and experiment checks. Individual complexity remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/FrontierResearch.lean`
- `formal/FrontierResearch/Hierarchy/PointCoverRow.lean`
- `formal/FrontierResearch/Hierarchy/PointFresh.lean`
- `formal/FrontierResearch/Hierarchy/PointPebble.lean`
- `formal/FrontierResearch/Hierarchy/PointRigidRow.lean`
- `formal/FrontierResearch/Hierarchy/PointShelter.lean`
- `formal/FrontierResearch/Hierarchy/PointStock.lean`
- `formal/audit.json`
- `notes/2026-12-14-point-stock.md`
- `research/claims/C133.md`
- `research/claims/C134.md`
