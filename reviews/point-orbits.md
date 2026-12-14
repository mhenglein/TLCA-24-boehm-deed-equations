# Review of simultaneous transfer with permuted data

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `13885d55d783563269df293cadf82d80e0a2a38e`

[Investigation, failed shortcut and limits](../notes/2026-12-14-point-orbits.md)

Independent AI readings and integration checks covered
the following ordinary proofs. They do not enlarge
the Lean inventory. Outside review is pending.

**C187–189.** At the moved coordinate an essential
packet survives. The sentinel rules out matching
outside its orbit. The coset order uses right
translation on table indices, with rⱼ j=1 in
C189. For repeated labels a transposition fixes
the actual projected data and therefore also the
table at a fixed record. S₄ suffices for the
stabilizer at five positions. One essential
position suffices in C189. Even on malformed
records the finite mergers identify only genuine
instances at a single fixed vector.

**C190–191.** Apply C116 to the joint list of
both sides per law. Clarified this after review.
Readback at high widths respects the specified
header exactly by separation and the duplicate
rule. The record proof uses the same mask and
raw operation at every law. Comparisons can be
arbitrarily nested. Erased header positions
cannot be used as essential positions.

**C192–193.** Recursive calls occur inside the
merger references. Read the actual finite terms
by descending through proper subterms. Restore
both reference and vertex readings before
completing a command. The elementary vector
sum survives simultaneous openings. The command
arities are 4,2,3 as required. This proof includes
zero merger layers. The word reader scans the
whole word. The proof extends a law by a common
suffix of distinct fresh letters for C174.
No decidability of the ground letter theory
or uniform bound on walks is assumed.

**C194–195.** Independent readings checked the
window wraparound at every shift, including
zero, and the preceding-window direction. The
projection sequence can be shared by cancellation
without assuming it periodic. The reinstatement
retains whole-field equalities in dead positions
too. The state walk has one tuple followed by
stars even when a tuple equals the star. The
rank argument first transfers the emitted lists
and walk. Subtracting the minimum height then
exposes a descent for each retained position
and justifies changing the labels. This extends
to a zero-length walk with distinct dead fillings.
Projection assumptions concern the shortened
or padded equations.

**C196.** The order bounds avoid losing the
header and having to project extra parameters
after padding. Nonheader fields cannot be bare
parameters in the second case. The iteration
command gives invariance without assuming that
the shifted observations already have a common
period. Essentiality follows by independent
extension and the erasure test.

**C197.** Normalization after a neutral normal
substitution lifts to the independent names.
The strictly positive contribution from the
third projection contradicts the finite cycle
sum. No normality of the feature program or
the extraction program separately was used.
The example excludes the specified finite
action on full triples. It does not exclude
a different transfer proof.

## Checks

Python 3.13.13. Five deterministic tests pass via
`python3 tests/test_point_orbits.py -v`. There
are no random seeds.

* All 81 records on four ternary coordinates, two
  conditional swaps and all six group elements,
  with direct reachability computed independently.
* The 120 permutations of a repeated five-entry
  header with its order-24 point stabilizer.
* Prefix closure on five small binary presentations
  versus explicit rewriting through length seven
  for queries of lengths zero to four.
* All 3,125 five-step height walks with changes
  between −2 and 2 at one mismatching pair of
  sequences. Direct variable identification
  checks both ends after minimum subtraction.
* The C197 direct and tuple inputs, including
  normality and η checks and an actual raw code
  against a deed at two markers. The independent
  named reducer uses 100 steps. Inconclusive
  comparisons fail this test.

The tests check finite consequences and indexing,
not the general λ-program kernels.

| Source | SHA-256 |
|---|---|
| [Tests](../tests/test_point_orbits.py) | `e24ed4db9b2498db7eed035c4f16012a2dca7dce9a0d686871e9c15dc9e6b3d8` |
| [C187](../research/claims/C187.md) | `a91c3b8d6ca6ede7b0c42476dcbc4f7381fc4660a7a3ae304d7d98b8a4bcd5de` |
| [C188](../research/claims/C188.md) | `f03b112d04e37d2830cf7765cc226e40d0dd3f111af9b946a82e9f3ab633ef0b` |
| [C189](../research/claims/C189.md) | `68836260cd041a118b268dfbb4c707e041fe49b80ae6d9228dfbed93f7fd5c44` |
| [C190](../research/claims/C190.md) | `65d6a25de7be84925f20115bfd59dae8b6e9bab510143c8943e43da3492cf831` |
| [C191](../research/claims/C191.md) | `7a3fb7e16a9c42e538e9572164242c31b1ee585ab40e3bf050146f64894c7972` |
| [C192](../research/claims/C192.md) | `a10c8bbfe8f86171e9a9df31bf71ad990fa14cc4d680e943efc5abe8cf26e643` |
| [C193](../research/claims/C193.md) | `51580b494b3b73f09d1ae4d1f0ed4b648378051636b213ef15d0c559a65b3d51` |
| [C194](../research/claims/C194.md) | `4068993f5f89bb1321b89734cb0b159519c9b7cce17c98f76a0fd883b63a6d8d` |
| [C195](../research/claims/C195.md) | `dda643b780f6effeed55d7f0cb32f73751c71f20ce7c8622f45050701de38ff4` |
| [C196](../research/claims/C196.md) | `c5c8002519c0c75e8fd5672e2c0f454db0db8e623f2909b707bb693d5be969bb` |
| [C197](../research/claims/C197.md) | `cbcdb96b3213e994fde22ea72ecf3181c60bac7d5dec8c005720a6acd402ada2` |
