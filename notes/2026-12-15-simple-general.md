# A Simple candidate does not guarantee recovery

15 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [Q008](../research/questions/Q008.md) · [A032](../research/approaches/A032.md)

**No.** One closed X satisfies [Simple](../formal/FrontierResearch/Hierarchy/PointCriterion.lean#L19)
and fails [individual recovery](../formal/FrontierResearch/Candidates.lean#L11)
for every exact common arity m ≥ 2 and shared admissible markers.
All four inputs are closed β-normal terms with all prefix names used.
Their internal η-redex counts are 0,0,1,1. Equality throughout is β alone.

## How to check the conclusion

[Ordinary proof](../research/claims/C204.md) · [Binary answer](../formal/FrontierResearch/SimpleGeneral/Answer.lean#L55) · [Full theorem](../formal/FrontierResearch/SimpleGeneral/Answer.lean#L29)

The original compares two terms after applying each to X. Only the
first prefix variable is then assigned. The encoded test at a closed S
supplies closed values for **all** prefix variables. In the witness,
the second variable b is both the head and a piece of data.
The data position contains b in one equation and λv.b v in the other.
If b receives a lambda these agree. Otherwise the head cancels and
the guard forces agreement. At X the guard passes but the still-free b
fails the closedness test. Its expansion passes the lambda test.

The [reader](../formal/FrontierResearch/SimpleGeneral/Build.lean#L100)
is built from the earlier closed-sample construction, the conditional
merger and a normal delay. [Pinning](../formal/FrontierResearch/SimpleGeneral/Pin.lean#L219)
allows other closed first readings. They must pass both remaining tests.
[Closed rows](../formal/FrontierResearch/SimpleGeneral/Equations.lean#L62)
give agreement on both raw and normalized codes for every closed probe.
[The free row](../formal/FrontierResearch/SimpleGeneral/Equations.lean#L102)
gives opposite bits at the same X.

The hardest step is proving Simple for **all** passive contexts.
[Literal reflection](../formal/FrontierResearch/SimpleGeneral/Literal.lean#L26)
detects the single permitted argument pattern in the auxiliary test.
[Replay](../formal/FrontierResearch/SimpleGeneral/Replay.lean#L131)
transports a successful test. [The induction](../formal/FrontierResearch/SimpleGeneral/Transfer.lean#L81)
decreases only the left display, allowing an arbitrarily large right display.
No search bound enters these steps.

## Boundaries

- A [different order-four candidate](../formal/FrontierResearch/SimpleGeneral/Answer.lean#L69)
  passes Simple and is recoverable. At arity one all closed candidates work.
- [No closed candidate with a head normal form](../formal/FrontierResearch/SimpleGeneral/Answer.lean#L107)
  can be Simple. In particular a deed cannot serve as X. Restricting
  **probes** to η-free deeds still gives the same counterexample.
- [The four-site family](2026-12-15-simple81.md) has no such counterexample.
  The new equations lie outside that family. The 81-row experiment supplies
  a regression check only.
- The proof does not infer equality from a single inclusion. It proves both
  directions. It does not address adaptive stopping or classify the exact
  complexity of individual recovery. The bounds in [C067](../research/claims/C067.md)
  still apply. The [main paper](../output/pdf/tlca24.pdf) predates this extension.

## Proof history

| Revision | Verified scope |
| --- | --- |
| [4a37f88](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/4a37f882141095dfe5547f1191d523221148c25d) | Ordinary construction under review |
| [31c3a48](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/31c3a489578170f8394641a8f36f0f8b4a5b8f5b) | Same closed rows and different original answers, without Simple |
| [1852843](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/18528431228aaf34c707500f8baf9d7540bec93c) | Passive contexts, support and auxiliary test |
| [f5ad443](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/f5ad443b25c0b8fb798bdae208941523e8a7462a) | Full Simple proof and padded inputs, clean reproduction with 3,505 audited declarations |
| [aebbd6c](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/aebbd6c09536cfff3f275569f7195119e855a922) | All binders used, exact η counts, clean reproduction with 3,510 audited declarations |

The first version left middle binders unused. The stronger version places
the remaining variables on the head b, keeping the tested position at b.
The initial arity-two equations are unchanged. The later head-form
control clarifies the difference between restricting candidates and probes.

## Reproduction

Use Python 3.11 or later and Lean 4.33.1. From a clean checkout run

```sh
out=$(mktemp -d)
LEAN_NUM_THREADS=1 python3 scripts/reproduce.py --formal --output "$out/check"
```

For just the Q008 proof and its imports, run the following from `formal/`.

```sh
export LEAN_NUM_THREADS=1
lake build +FrontierResearch.SimpleGeneral.Answer
lake env leanchecker --fresh FrontierResearch.SimpleGeneral.Answer
```

The full command also checks the exact [axiom inventory](../formal/audit.json)
and replays the aggregate. The targeted command alone does not audit
the full inventory.

## Verified handoff

The last proof revision is [84fbeea2e2c3e197fb8e2d15e6e5de288145d54c](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/84fbeea2e2c3e197fb8e2d15e6e5de288145d54c)
on `codex/TLCA-24-simple-general-20261215`. Its main base is
[413332eb316a7def020d3e38ea069a82f23ef2ec](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/413332eb316a7def020d3e38ea069a82f23ef2ec). Later edits clarify
plain comparison trees in the written argument and record the
[internal reviews](../reviews/simple-general.md), evidence and status.
They leave the formal sources unchanged.

- A single-thread clean reproduction passed with Python 3.12.5 and
  Lean 4.33.1. All 143 tests passed. Experiments E001–E003 passed.
  E002 keeps its expected unknown for the termination control.
  None of the three experiments is a proof dependency.
- The build and fresh kernel replay passed across 346 Lean modules
  including the aggregate. All 3,343 earlier audit records are
  unchanged. The 13 new modules add 171 records, giving 3,514.
  Of the new declarations, 20 use no axioms, 4 use only `propext`,
  91 use `propext` and `Quot.sound`, and 56 also use `Classical.choice`.
- All 840 clean checkout file hashes matched the proof commit.
  GitHub matched the same file objects and modes. The
  [receipt](../results/simple_general.json) pins the proof inputs,
  selected statements and exact axiom sets. The existing length
  warning on STATE.md remains. The branch push does not trigger
  the main and pull request workflow.

TLCA-24-simple-general releases the paths in the
[original claim](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84#issuecomment-7734986636)
and [link updates](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84#issuecomment-7736383898).
This is a branch handoff. Recheck the aggregate and inventory if
integrating alongside other changes to Lean. Q008 is resolved.
The exact complexity question in issue 84 is still open.
