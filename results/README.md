# Verification evidence

## Entire closed solution sets, historical check

[Clean source receipt](whole-relation.json) at [a54a69e](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/a54a69e6c98a06e9f63e63c650e50d146048124f), 13 December 2026. Python 3.12.5, macOS arm64 and the existing Lean 4.33.1 installation. The runner used a fresh local clone with no hard links. After checkout it hashed the tracked inputs and left the tracked tree clean. This is the receipt for C005-C007 at that revision.

| Check | Outcome |
| --- | --- |
| Repository checks and 35 tests | PASS |
| Lean build with no external Lean packages | PASS |
| Exact axiom sets, all 203 theorems | PASS |
| Fresh kernel replay of FrontierResearch and its dependencies | PASS |
| Experiment manifest | NOT_RUN, zero entries |

The [inventory at that revision](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/a54a69e6c98a06e9f63e63c650e50d146048124f/formal/audit.json) had 30 declarations with no axioms, 15 with just propext, 125 with propext and Quot.sound, and 33 with those two plus Classical.choice. The main two theorems Rows.classification and Rows.counterexample are in the last group. The original 111 axiom sets are unchanged. The additional 92 include the guard, enumeration, recursion and reduction invariants. No project axioms, proof placeholders or native evaluation are used.

The empty experiment manifest yields the aggregate label INFRASTRUCTURE_ONLY. The separate formal, infrastructure and gate fields all read PASS. The receipt covers the source checkout at that commit. Installation, external peer review and priority are outside its scope. See the [verification protocol](../docs/reproduction.md).

## First paper, historical check

[Clean source receipt](verification.json) for [9a76852](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/9a76852eed8408c0a00d98b050c9a38419f3feab), 13 December 2026. The runner cloned the committed checkout without local hard links, hashed the tracked files and checked that the tree stayed clean. The proof at that receipt was identical to cde8b27. The new audit above supersedes this inventory for the combined project. See [review](../reviews/README.md).

| Check | Outcome |
| --- | --- |
| Registry, generated index, links and 35 unit tests | PASS |
| Lean 4.33.1 build and exact inventory | PASS, 111 theorem declarations |
| Fresh kernel replay of the aggregate and its imports | PASS |
| Experiments | NOT_RUN, empty manifest |

The receipt labels the experiment-free suite INFRASTRUCTURE_ONLY. Read the separate formal and gate fields. Python 3.12.5 and existing Lean binaries were used. No downloaded Lean project dependencies.

The [historical inventory](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/9a76852eed8408c0a00d98b050c9a38419f3feab/formal/audit.json) allowed no axioms for 15 declarations, just propext for 11, propext and Quot.sound for 63, and those two plus Classical.choice for 22. No theorem uses sorryAx or a project axiom. A replay uses Lean's kernel and cannot detect an incorrect mathematical specification.

[Reproduction commands](../docs/reproduction.md) · [Formal guide](../formal/README.md)
