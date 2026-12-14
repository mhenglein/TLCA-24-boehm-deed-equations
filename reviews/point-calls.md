# Review of tests on surviving calls

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `54d0b00471fd858661c5713b5ac1213975ed3e70`

[Route and alternatives](../notes/2026-12-14-point-calls.md)

## Proof checks

Ordinary arguments using previously checked results.
Independent AI input and local review. No outside
human review or new Lean declarations in this group.

* C154. Both bounds on indices use j≤n<d. At a bare
  proxy the internal v sees an external variable in
  its operand. In a test on a spine a spare marker
  is available even at the last possible binder.
  The finite list of head forms belongs only to
  the existence proof. The single β test uses the
  original syntax alone. Erasure returns to the
  unsplit term via C151 at depth one. The inserted
  variable z in h z has no qualifying head profile.
* C155. Independent review checked the single-marker
  version and the bound on receiver indices. A
  genuine child uses induction on source size,
  a spare marker uses induction on the path length.
  Ordinary data copies and copies in the test have
  different assignments. Only the former survive
  Boolean projection. At an external head the test
  stays neutral, even when the name has a proxy.
  At λz.z b the head test and closedness test give
  different answers. At I and λx y.x y both tests
  agree, yet exact packets in a join remain distinct.
  A local bound outside a tested operand cannot
  occur in the selected packet. No η conversion is
  used in the split theorem.
* C156. At every exit the truth assertion applies to
  the comparison before making actual assignments
  to the new variables. Keep only maximal initial
  blocks on x, trimmed to the last unary field.
  A new closed edge involving x cannot be forged by
  consuming a guard inside another argument, since
  the replacement still contains a fresh variable.
  The second filling may use both * and ° fields
  of the **same** word. The βη comparison separately
  reattaches closed fields at an exit past a shorter
  blocked prefix. For example use p x, p x I and
  p x I (ηx) with p rigid. The middle usage must
  read as z_(x) I, and the longer word may use an
  unrelated value. A spare binder or later arguments
  are handled by the applied comparison of C152.

## Finite checks

`python3 -m unittest discover -s tests -p test_point_calls.py -v`
passed all three groups. The new closure machine
performs ordinary weak head reduction of the actual
markers with a 300,000 step limit per case. Exhaustion
would be UNKNOWN. The profile cases cover every
allowed triple at d=2,4,6 for three selected sets.
The path cases compare the resulting head with
direct free-variable analysis at eleven terms.
There are 256 paths at m=4. The last group checks
the varying order at two η-related arguments and
the original and raw readings of overlapping calls
with projection markers at exact arities 2 and 4.
No bounded result establishes the general theorem.

| Source | SHA-256 |
|---|---|
| [C154](../research/claims/C154.md) | `202902b804f865af7e0f9b908646cbd919521063bff4a57f04f061f4c396052b` |
| [C155](../research/claims/C155.md) | `3104ec6330d422c8f6ab3d3f0f29e9a6743e40c9f1c3fb94aa536c2f4972e14b` |
| [C156](../research/claims/C156.md) | `d44f2896691fc34a6e022bba7bc43f31752c163dbb0f0a1717649a28841de687` |
| [Tests](../tests/test_point_calls.py) | `9b5bbc3b8e24bceedfc93fe470804fbc56b87f50ac0821691f09a9cda9f9d8c8` |

The regenerated index and
`python3 scripts/check.py --experiments --receipt work/calls-research.json`
passed on Python 3.13.13, 95 tests, E001 and E002
including the expected UNKNOWN. Formal check NOT RUN
for these prose and test changes. The prior formal
boundary is [C151–C152](point-saturation.md).

A second independent read of the listed C156 revision
confirmed the strict-prefix test, both restorations and
the trailing-field correction. The larger pattern
p ((q x) (q x) x) is outside the claim. In particular
the argument does not authorize cutting out this entire
call solely on the basis of p exposing a lambda.
