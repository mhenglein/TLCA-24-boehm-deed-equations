# TLCA 24 · Research checkpoint

14 December 2026 · [Main baseline](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/f17d5857075e6e697db51eea791ea22276703865) · [Coordination issue](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [Previous snapshot](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/810ff75104fa0e638b0daaa10ce7f0e98207b478)

Main now includes work through `7896c789b7faa01f1532ad46059f01a55f07636b` and supersedes the earlier snapshot for that work. This draft uses source revision `7896c789b7faa01f1532ad46059f01a55f07636b` and selected files listed below. Cite the published results on main. Treat later additions as provisional.

## Where to resume

C097 is on main. Check guarded open laws and nested arguments against the two typed reader restrictions. The obstruction only concerns those classes. The exact complexity of individual recovery remains open.

## Verification

Check the latest issue, ownership and main before editing. Start with the pinned tools in a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

The baseline was checked separately. This draft was checked for file integrity only. Check for missing imports, ledger entries and tests. Verify the exact hypotheses and complete the relevant replay or proof review before integration. Carry only reviewed changes to a fresh branch from main and keep RESUME.md off main.

## Differences from main

No additional proof files. Only this resumption note differs from main.
