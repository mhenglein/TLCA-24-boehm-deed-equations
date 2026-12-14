# TLCA 24 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/0f24af566f5257ae3341faa280bfc30ca449fb0b) · [Research issue](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [Previous snapshot](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/eb49213224c09920d2dd9529b27412fd39e16543)

Main includes the verified work through `2cfe64e8d766e9314340b6bc7261dde519009bab` and supersedes the earlier draft for those results. This snapshot uses research revision `2cfe64e8d766e9314340b6bc7261dde519009bab`. This draft now matches the published research. Earlier work is preserved in the branch history.

## Where to resume

The finite retaining probe criterion is on main. Separate the complexity of this test from the remaining individual recovery question. Check the hypotheses on fixed arity and promised inputs before using the classification.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

The previous draft is superseded by main. Only this resumption note differs.
