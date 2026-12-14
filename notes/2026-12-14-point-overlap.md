# 14 December 2026 · Shared application payloads

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md) · base `54d0b00471fd858661c5713b5ac1213975ed3e70`

## Question

Can [C147](../research/claims/C147.md) admit
arbitrary neutral argument expressions supplied
to a continuation? A guard need only pass on
the given open pattern. Every tuple it accepts
in the display semantics must entail the switched
law at every Simple solution in the open reading.
No exact image theorem is required in general.

## Widths attached to arbitrary neutral prefixes

Consider the tuple η^{kᵢ} Tᵢ on external letters
y alone, Tᵢ neutral normal. For arbitrary Qᵢ try
to characterize preservation of every equation
of the tuple, even with arbitrary λ contexts.
Require Qᵢ=βη^{kᵢ} Qᵢ as a β-equation and for each
overlap Tⱼ=Tᵢ V₁…Vₗ require

    ηᵈ Qⱼ =β ηᵈ(Qᵢ V′₁…V′ₗ),    d=max(kⱼ,kᵢ−l).

Read V′ using all parses of the literal V with
any y occurrences under Tₕ followed by at least
kₕ further arguments. Coherence at a join would
follow by comparing marked prefixes and descending
to the extra spines. A shared external name in
a literal Tₕ must not refer to an ambient local.
Try to turn this criterion into a grammar with
symbolic normalization as in [C116](../research/claims/C116.md).

## Proposals from independent investigation

For a shell λz₁…zₖ.h (z₁ U₁) … (zₖ Uₖ)
with lists of neutral U on a separate alphabet,
test each visible subset as in [C145](../research/claims/C145.md)
and use C120 on its projected payload tuple.
At an omitted index the common head ignores
that argument and exposes the corresponding
lambda. Specialize the original law to heads
discarding those positions and use C116 on
just the visible payloads. On a display an
actual essential projection must pass all
smaller projection tests. Derive this using
the Simple solution testing a smaller projection
rather than assuming an arbitrary projection
property. Check differing widths and sharing.

If the letters overlap the head alphabet, an
example requiring an extra test is the pair

    λz.h (z t)         λw.f (w (h t)).

Even when h ignores its operand, the first
component applied to I recovers h t. Try
including all permitted selectors. In a unary
shell with payloads x and x y, erasing h gives
h=λ_.a with a a fresh residual letter. An operand
t hidden only in an erased component must still
supply any application to the same head h which
can be obtained by a selector.

The proposal tracks variants obtained by making
some parameters visibly expanded, erasing heads,
or freeing application payloads. At unary heads
the partial observation Fₕ is ηh. An observed
application h t can be evaluated from Fₕ if t
is known. It also has a selector equation if
an erased callback with that head contained t.
A comparison at a raw join may see an erased
head enclosing arguments whose letters are
invisible elsewhere. Keep these arguments in
a larger syntax within that head. Whether this
remains safe with arbitrary nested applications
and η padding requires proof. For instance at
a two-input head one sees η²h, which only
constrains η(h t), leaving the bare h t
unresolved. Try using the preceding width
criterion to handle exactly these deficits.

## A proposed undecidable instance

Independent exploration found a candidate fixed
mixed-width tuple where the decision result of
C117 could fail. Try (η³x,y,η(x y),x (ηy) Z_c,c)
with Z_c=λu v.c v. The overlap equations put
the same two calls on a common argument when y
is an abstraction. One extra η at the result
can hide an exposure. Include the exposed result
as a separate escape in the countermodel. Check
carefully which unsafe applications can be
tested at a display and what level of consequence
is implied by hard examples. A reduction of one
problem with a fixed positive law to halting need
not give a decision procedure or imply hardness
for individual recovery.
