# 14 December 2026 · Unequal curried lengths

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md) · base `66cde22bdad2e6e0a9dc2b56f3fdaf38e5bb372c`

## Target

One remaining case of C179 is

    X P₁ … P_m =β X Q₁ … Q_n,    0 ≤ m < n,

with neutral β-normal arguments on external parameters
alone. The two **input** prefixes have the same maximal
length throughout. Simply padding the short side changes
the equation, while cancellation at infinite order would
lose information. Seek a single row at a given Simple X
which preserves this open law and reflects every normal
comparison at once. In the positive use the free final
name with a single argument, abstracting all external
parameters. The negative need not have this special shape.

## Proposed tests and split

For finite order k cancel the matching final m−k
operands. At each peeling of a remaining block of
length d=n−m, lift through the neutral substitutions.
First try a hypothetical all-high-width instance as
in C171. It ought to force projection even when two
fields of the original instance occur one within the
other. Iteration would give a word on k indices with
a shift of d places. Check that a sufficiently late
block is entirely live in the residual operator.
Transport C116 through the deletion by rebuilding
the original equation on passive slots. A reader
must account for the accumulated suffix, including
when the number of following arguments changes.
Compare its forward paths against explicit graph
reachability.

For infinite order use the periodicity of the mask
of live positions after the short prefix. Store each
successive block as one token, with a fresh tail name
to prevent spurious matches. The G proof must then
allow data which expose infinitely many lambdas and
list extensions at fresh names. Check both the rank
argument and the exact β cost of exposing more
binders, including a final incomplete block.

## Results

The projections work by using only one extra
instance with all slots expanded from names.
[C182](../research/claims/C182.md) forces a
sequence of bare projections. The mismatch of
lengths gives a block shift. Keep this block
*on the new vertex* in the extension [C181](../research/claims/C181.md)
of the earlier quotient. Reinstating the whole
equation at X in [C183](../research/claims/C183.md)
avoids making any Simple assumption at the
residual program. It is important to retain
the mandatory projections even from positions
dead in that program.

At infinite order a fresh tail field distinguishes
an empty list from a list containing an empty
block. Extending [the rank](../research/claims/C184.md)
by arbitrary fresh-name operands makes it possible
to compare even two partial calls at different
phases. One proposed approach to C116 stripped the
new completion binders after each transition.
This raises a question about cuts inside expansions.
The proof in [C185](../research/claims/C185.md) uses
the pre-round expression at the first transition
where no new slot appears. This dispenses with
stripping.

The [combined transfer](../research/claims/C186.md)
covers one curried law with **all** internal lengths.
The result has an ordinary proof. See [review](../reviews/point-tails.md)
and [tests](../tests/test_point_tails.py). The exact
complexity of individual recovery remains open.
The next question is whether several different
active laws can always share one row, especially
when the projection positions or the changes
in length differ across laws.
