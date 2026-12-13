# Verification evidence

[Clean source receipt](verification.json) for [9a76852](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/9a76852eed8408c0a00d98b050c9a38419f3feab), 13 December 2026. The runner cloned the committed checkout without local hard links, hashed the tracked files and checked that the tree stayed clean. The [proof](../formal/FrontierResearch.lean) is identical to cde8b27. Later edits concern documentation and the rendered paper. See [review](../reviews/README.md).

| Check | Outcome |
| --- | --- |
| Registry, generated index, links and 35 unit tests | PASS |
| Lean 4.33.1 build and exact inventory | PASS, 111 theorem declarations |
| Fresh kernel replay of the aggregate and its imports | PASS |
| Experiments | NOT_RUN, empty manifest |

The receipt labels the experiment-free suite INFRASTRUCTURE_ONLY. Read the separate formal and gate fields. Python 3.12.5 and existing Lean binaries were used. No downloaded Lean project dependencies.

The [inventory](../formal/audit.json) allows no axioms for 15 declarations, just propext for 11, propext and Quot.sound for 63, and those two plus Classical.choice for 22. No theorem uses sorryAx or a project axiom. A replay uses Lean's kernel and cannot detect an incorrect mathematical specification.

[Reproduction commands](../docs/reproduction.md) · [Formal guide](../formal/README.md)
