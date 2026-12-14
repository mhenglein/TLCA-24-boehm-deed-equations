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

## Two assignments for an unsafe application

An independent proposal uses the finite overlap
conjunction itself in the C117 construction.
Keep two rows whose outer node and tail labels
are all different frozen Ω W. Compare a display
in one position to an arbitrary expression in
the other. In the second position an arbitrary
calculation can produce the exact first label,
but a **literal** forged label would remain the
same in the second assignment. Thus a matching
label must come from the intended symbolic atom
or node. Transfer the guard by taking the simpler
expanded field first in each overlap. Its number
of nodes is strictly smaller. A crossing with I,L
must occur at both rows since a reduction to these
normal forms erases the rigid marked values.
Test the resulting c.e. upper bound on **all**
solutions separately from common consequences
over just Simple or recoverable solutions.

The earlier proposal on the five-field tuple
omitted the possibility Q=ηQ. From P Z_C and Q
one obtains initially only η(P Z_C)=ηQ. If Q is
rigid and P Z_C is rigid then cancel. Otherwise
add the escape Q=ηQ or use P Z_C=ηQ at a lambda.
Test R Y L=I by lifting through the tail tags.
A solution forced by the overlap presentation
need not itself have an exact tagged row.

## Actual encoded inclusion

Packing a law as b U(a)=b V(a) with U,V free of b
is not a logical equivalence between common truth
of laws and unrestricted encoded inclusion. There
is a row with b a one-argument merger and a rigid.
A second with b rigid and a an unconditional switch
may suffice to decide all inclusions from this
positive. Check the root lengths, partial calls,
extra arguments and common profile restrictions
of C094–C095. Look for a proof working even if
the argument list itself contains b.

## Fixed positive encoded inclusion

To retain the undecidability in the *encoded*
comparison problem change the terminal switch arms
from I,L to b,ηb, keeping b as outer head. Thus
an exposed b satisfies the premise and target
automatically. At rigid b a solution must expose
all slots, since the terminal arms differ. The
two labels now test for a crossing against these
two tails, first at a display and then at an
arbitrary symbolic expression. Try comparing with
the literal atom or its expansion recursively.
In the halting reduction the countermodel can
simply merge the two terminal arms conditionally,
without having to be Simple. For equality pack
the premise and conclusion together on the right
comparison. Check Σ⁰₁ membership for an arbitrary
negative against this *one* fixed positive, and
whether an analogous test applies to equality.
For several laws the rows may pick different
guards. A bound growing exponentially with the
node count should leave enough matching rows
to apply the induction one level down.

## A fixed positive with a harder inclusion problem

An independent construction on a pair [y,y I]
compared with [y,y L] uses both argument programs.
C119 gives equality of U_e(b),V_e(b) at every closed
b precisely on totality. Encode a pair of arbitrary
programs by a normal t with two specializations t I
and t L. At h use data comparing b,ηb and a second
controlled occurrence at t. Check the nesting and
the crossed direction of the merger, and whether
the positive comparison can actually hold at a
Simple X that rejects the negative. For a fixed
positive E not reflexive at its expanded profile,
C095 leaves only finitely many candidates for equal
solution sets. For equality hardness with E fixed
look for two laws whose only difference is b vs
ηb when the head b is rigid. A single such width
overlap law is limited by the two-row upper bound.

## One variable and fixed equality

Independent exploration supplied a different fixed
positive with one η at *each* equation, including
at unary arity. Set r=b (λw.Δ) Δ a₁…a_(k−1), d=b r,
and feed b a two-binder handler ignoring its first
argument. In the interesting branch b=λx.x W(x)
and d is rigid. Read the closed enumeration index
at b I and test membership using the conditional
merger. At d exposing a lambda the expansion need
not be distinguished. Recheck j=0 and j>1 separately.

For fixed clean inclusion replace the second d in
the fixed comparison by I. For the common-left
single η equality put the clean guard and the new
second field at the same d, varying the premise.
C095 suggests a matching minimality statement for
equality with fixed first equation. If either side
of a nontrivial equivalence has no body η-redex
it cannot collapse after completing a single head.
Check the common-expansion profile and the
nonuniformity of hardwiring finitely many pairs.
This concerns comparing sets of encoded solutions.
In particular the usual unary recovery principle
remains true.

## Results on overlaps and fixed inputs

[C159](../research/claims/C159.md) gives the finite
presentation. [C160](../research/claims/C160.md) verifies
the test using g^n+1 labelled rows at node depth n.
The number two suffices for one law but fails for
two laws in this construction. [C161](../research/claims/C161.md)
uses the repaired disjunction to show halting
hardness even for one law, with one recoverable
countermodel to all the negative instances.
[C162](../research/claims/C162.md) distinguishes
open-law consequences from the actual fixed
positive inclusions. [C163](../research/claims/C163.md)
establishes the harder inclusion with a shared
pair coordinate and the obstruction at Simple.
Consider whether any fixed-positive construction
can still force a loss at a Simple X.
