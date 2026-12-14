# TLCA 24 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/f17d5857075e6e697db51eea791ea22276703865) · [Research issue](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [Previous snapshot](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/08b0fce9eee981c9dbd50fc61d952c9edafd3f4c)

Main includes the verified work through `7896c789b7faa01f1532ad46059f01a55f07636b` and supersedes the earlier draft for those results. This snapshot uses research revision `7896c789b7faa01f1532ad46059f01a55f07636b` and selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Check C098 and the subsequent candidate claims about nested calls against the two reader classes in C097. Confirm the exact candidate assumptions and distinguish the ordinary arguments from Lean coverage.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `notes/2026-12-14-point-paths.md`
- `research/claims/C098.md`
- `research/claims/C099.md`
- `research/claims/C100.md`
