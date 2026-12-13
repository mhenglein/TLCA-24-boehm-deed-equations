# Partition closure for finite edge graphs

13 December 2026. Claim #32 / A010. This note covers the executable closure
operation and its local soundness and consistency proofs.

## Goal and scope

For a finite list of graph edges, start with the least colour identification
that joins two requested roots `p` and `q`. Repeatedly inspect the finite list
of ordered edge pairs. If two edges have the same coloured source and the same
argument after colour renaming, identify their distinct coloured outputs.
`close es p q` is the resulting colour map. This file proves only the finite
graph facts needed by the partition route; it does not claim that every graph
arises from a source equation or that the partition is complete for the whole
TLCA question.

## Proof outline

1. `merge c x y` replaces the current colour class of `x` by the class of `y`.
   It is monotone as an equality relation, preserves already equal colours,
   and forces `merge c x y x = merge c x y y`.
2. Build all ordered edge pairs and filter those whose coloured keys agree but
   whose output colours differ. One loop step merges the outputs of the first
   such pair. A merge cannot create a new output distinction. The selected bad
   pair disappears. Thus the filtered list length strictly decreases at every
   nontrivial step. Fuel equal to the total pair-list length is sufficient.
3. If the loop ends with no bad pair, the definition of `Consistent` follows
   directly. The initial merge and every later merge preserve the equality of
   `p` and `q`, giving `close_eq`.
4. For soundness, assume `Holds es s` and that `s` respects the current colour
   map. For a bad pair, congruence of the equal source values and the renamed
   arguments gives equality of the two right-hand sides. `subRen` and
   `subCongr` (using `finiteScope`) convert equality of `ren c e.arg` and
   `ren c f.arg` into equality after the current substitution. The edge
   equations then force equality of the two output values, so the merge keeps
   `s` respectful. Induction over the loop establishes `close_forced`.

## Limits and checks

The first draft tried to decompose filtered membership as a pair and
passed an extra hypothesis to the induction. The repaired proof uses
`List.mem_filter` and a strict sublist argument. The following check passed
on Lean 4.33.1 after that repair.

```sh
cd formal
LEAN_PATH=$PWD/.lake/build/lib/lean lean -DwarningAsError=true FrontierResearch/Partition.lean
```

The integration exercises the executable loop in Decision.lean.
The loop compares every pair, including duplicate edges. No performance
guarantee is claimed. The paired applications give a termination bound.
