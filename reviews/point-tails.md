# Review of unequal curried lengths

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `66cde22bdad2e6e0a9dc2b56f3fdaf38e5bb372c`

[Investigation](../notes/2026-12-14-point-tails.md)

These are ordinary proofs using earlier results.
The modified commands in C181 and C185 are not
part of the earlier kernel theorems. Integration
readback and independent AI proof checks covered
the following points. Outside review is pending.

**Finite order.** A forward step attaches the
block computed on the new vertex and puts it
before the existing list. The direct proof
compares both histories before any cancellation
of ordinary operands. A variable-headed reduct
would invalidate lifting at a prefix. The head
lemma excludes it. The one all-expanded instance
suffices through all iterations. The operand
minus binder difference is positive at every
nonbare projection. Whole-field assignment
preserves both shift identities. We clarified
that distinctness is up to bound names. The
claim at the residual operator follows from
a passive equation on X, including at the
hypothetical high widths. There is no inherited
Simple assumption.

**Infinite order.** The rank requires tests
using arbitrarily many extra names of width
zero. The induction includes substitution followed
by arbitrary small arguments. Testing a rebuilt
S abstraction at fresh names excludes head a,
and the Δ test excludes own-binder heads. The
two independent ways to handle high widths were
to strip completion wrappers immediately or
to use a final transition with no new marks.
C185 uses the second proof. At the gate, d>0
guarantees the application to the state costs
zero after delivery. One must compare the phases
before completing the partial blocks on both
sides. A fresh tail forbids deleting a block
from the empty record. Even a block containing
no live data must retain its token.

**Encoding.** In C186 the last name b is free
at the original comparison, so the two abstractions
can be compared under it. At the row we use only
congruence in this direction. The same finite row
is realized on both equations. There is no appeal
to η-conversion of the inputs or to an adaptive
query procedure.

## Checks

Python 3.13.13, deterministic, no seeds.
`python3 tests/test_point_tails.py -v` passed
all five tests. Compare restored tapes to direct
undirected reachability for every pair of functions
on sets of sizes 1–3 with two block lengths,
binary words of lengths 0–3 and at most three
moves. Check the shift identity for k=1–3,
d=1–2, binary field values and index lists of
length 3d. The remaining tests check the finite
cap on a grammar sample, three token extensions
at all masks of widths 1–4, and the C186 example
at a concrete distinguishing deed with the shared
markers from the independent named reducer.
The reducer limit is 100 steps and an inconclusive
comparison fails the test. These checks do not
establish the unbounded conclusions.

| Source | SHA-256 |
|---|---|
| [Tests](../tests/test_point_tails.py) | `639260ae066e523c36c211eadcd5d567bb3b7c7639446c810b0bad2eb29a1b3f` |
| [C181](../research/claims/C181.md) | `f59052542a80d90f3f7adfd8ecdd20ad2f340b98624f3141776819df5daefc6e` |
| [C182](../research/claims/C182.md) | `041fe0a566344ab95318e36ddc6c9fe6a606eb28df0079818564edb0347df9db` |
| [C183](../research/claims/C183.md) | `cb483de4c463ad68bd27df51f74e631fc62150db882004f1a5e91c2894797176` |
| [C184](../research/claims/C184.md) | `80868ec3ed88ab37decd40b2928e6072be9f4fe7e90f862f413386164a7faf26` |
| [C185](../research/claims/C185.md) | `7ad4c43ff033ab4085ca90dc4de239dd6a2bc7e32beba018b1da7dfebc47fffe` |
| [C186](../research/claims/C186.md) | `532a29bda7c7fe03696aea425e26001d8cff78d1df3c79cc75f19e3572d60278` |
