# Review of simultaneous independence and switch laws

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `402a12ded5d5be54051cbcc12f0bc1cbefde1bcb`

[Investigation, examples and limits](../notes/2026-12-14-point-widths.md)

Independent AI proof and implementation readings and
integration review covered four ordinary proofs. No Lean
check or outside mathematical review of these new results
is claimed.

**C115.** Both normalization modes were checked with
general-only locals, width zero and partial applications.
Only genuine source descent needs the bound on the probe
indices. The separate probe computation does not duplicate
a new source head. The packet before the missing arguments
contains the selected marker in the failure case. It is
inert when inserted under any binders.

**C116.** Two readings independently checked nested packet
matches in test fields. Projection keeps the actual data.
A positive probe or a fresh completion variable is visible
there, so a match occupies an original prefix. Maximal
cutting rules out a matching extension across a boundary
of inserted data. Thus the selected occurrence from a
failed cut test is private. The maximal-mark proof also
covers the initial replacement, with the original external
names serving as markers. Free widths never decrease.
Every covered instance within the limits has an exact
match of the free orders after finitely many steps.

**C117.** Checked the least fixed point argument for
strong normalization on the stated classes, including
the empty argument list and addition of a head contraction.
The display rank only has to decrease on one side.
The excess-order guard remains valid for the reader's
own unrestricted exactness proof. For the converse in
C115, the final version spells out that partial expansions
preserve success at the final widths.

**C118.** A neutral normal substitution preserves rigidity.
The positive law therefore forces sufficient initial
lambdas independently of the conclusion being tested.
The induction bound in the reflection proof concerns just
the first display. The target solution may expose more
lambdas on the same expression. Added the one-sided uniform
bound and direct references to both encoded bit lemmas
after review. The slot count and exact outer arity are
separate. Nonrigid last values were not cancelled.

**Executable checks.** Static review agreed with the
slot order, shifts, cutting and recursion of the
[implementation](../experiments/point_widths.py).
Seven [tests](../tests/test_point_widths.py) passed under
Python 3.13.13, including named reductions with the
independent reducer of issue 61. There are no random
seeds. The investigation gives the finite ranges.
Added the direct unittest entry point after review.
The implementation can exhaust Python recursion depth
or memory. Bounded examples are checks of the proof,
not evidence for unrestricted completeness.

| Source | SHA-256 |
|---|---|
| [C115](../research/claims/C115.md) | `5f1d0a31d24e9e14981f1a683c50cf0cc70266a9501ff29b1bc8d6998e2646e1` |
| [C116](../research/claims/C116.md) | `5c364601df8a172b3cfe44f569c06dbeb24bfd4da5e22d7ad0c7039d6494b951` |
| [C117](../research/claims/C117.md) | `595097dac3abed16973990962da042a2be37b46e962e3a657c4f0b36a42fe96a` |
| [C118](../research/claims/C118.md) | `3f6412ee55712a9b6e773de1f871d9279c8071cf6e805ca3d5cd79b335dd3175` |
| [Procedure](../experiments/point_widths.py) | `5d2b24ca59c7cbe70d5aeefd0ffbffe78ab5a32a73765d526db2e8f9dbd79ac8` |
| [Tests](../tests/test_point_widths.py) | `b3ff5ea6244503a18a5d7ca7977072b3ac035571af578bddb7a3effadc7e7a8c` |
