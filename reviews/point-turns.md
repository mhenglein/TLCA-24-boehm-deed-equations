# Separate projections and overlapping calls

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `02e25b62b05fa51456c980b0d0fb8c4a670a66bf`

[Investigation and rejected approaches](../notes/2026-12-14-point-turns.md)

Integration readback and independent AI readings.
C173 has a kernel proof. The applications in C174–180
are ordinary arguments. Outside review is pending.

**C173.** The relation on open terms includes β,
symmetry and transitivity. It is an equivalence
without a context rule. A forward image lying on
the right endpoint family suffices for exactness
because the backward comparison recovers the left
endpoint at that very instance. The formal proof
projects at a genuine join and compares both
centres within one restored term. Neither global
invertibility nor a bound on the path appears.

**C174–175.** Lifting through variable identification
is legitimate because a name cannot become a
lambda by that identification. Only the live
coordinates must be transported. For compositions
the deficit is a lower bound, so every operand
requiring S in the composite already had that
demand. The exception for a junction uses a
separate calculation from each visible end.
The two-law case uses the common projection to fix
the parameter vector along the entire walk. A
shortest simple path has at most two edges. A
walk with repeated incompatible layouts and no
such bound would need another argument.

**C176–179.** The raw component protects erasure
through nested nodes. It need not preserve every
equality in isolation. At variable systems, a
partial selector still keeps the second packet.
A captured c u stays rigid whatever the order
of u. At fixed literals the dead positions are
protected even on inputs outside the layout.
The single marker in C179 works because C102
supplies independent fillings. The curried
variable result in C179 explicitly uses a bound
on the lengths. Direct application of X at the
node uses all d children. Internal arity d and the
common input arity are separate.

**C180.** The independent reading checked the count
arithmetic, wrong-head trial, preservation inside
nested parameters, the two trailing observers and
the one-edge bound. An earlier trial dispatched
two observations separately and did not justify
a common operator against an arbitrary input.
The repair dispatches only J and compares J(t)
and J(t)B(t). The argument is one-sided at the
designated mismatch. Both tuple lengths are
positive. The closure in the proof is finite
relative to the requested list of comparisons.
It supplies no uniform bound on witnesses to
individual failure.

## Checks

Pinned Lean 4.33.1 on one thread. Lake build and
the axiom audit passed. The previous 3,002
dependencies are unchanged, counting declarations.
Three of the eleven added declarations have
empty axiom sets and eight use only propext
and Quot.sound. The formal checker and the
standalone checker each passed with fresh kernel
replay. Six deterministic tests include all
746 ordered pairs of transformations of sets
of sizes 1–3, the composition checks, restoration
and dispatch. These finite checks cannot prove
the universal transfer implications.

| Source | SHA-256 |
|---|---|
| [PointReversible](../formal/FrontierResearch/Hierarchy/PointReversible.lean) | `6c5ba34af5da8078933c9eb27b159bc63cd4d141cb8f2e5b35db7dc3d21ae4b3` |
| [Tests](../tests/test_point_turns.py) | `39652364ce6c067928fdd4641ff1b78f556aecf165641dd89d541bc33062fdb1` |
| [C173](../research/claims/C173.md) | `26a72bfcf5cb5a932e5e5d7c86043cba5fdb129e42e2c3e66327fef2efa4e91c` |
| [C174](../research/claims/C174.md) | `64c2d2701bd20bb3d1d01c83f19765f9824db9e1ec516af36414b5a6bc9b332a` |
| [C175](../research/claims/C175.md) | `28f134b79275a1fb47bfa01adf7e584b58d413f7f4f261f75c1a218ec47917be` |
| [C176](../research/claims/C176.md) | `7dd8054b4f750cd2041419374c3181d311dfa5ef9923545a546607ec8ff004c5` |
| [C177](../research/claims/C177.md) | `b80ade4dca0972c55be966fa40fbf706b2d1607443fbd0f89d85f542d766eb86` |
| [C178](../research/claims/C178.md) | `8005cfe183145119d49bb334b689e34624758c6b1c2ba0b0d4e5c73a4165d24c` |
| [C179](../research/claims/C179.md) | `ebfabaa9c19f49dafa2fcc7f6f5eee23e8fce271beab6a3fd14c93614a87f823` |
| [C180](../research/claims/C180.md) | `3803dd7efcf99779fafe0e67b7235687bbf1a7734f9b940a2605c34acbd7bf79` |
