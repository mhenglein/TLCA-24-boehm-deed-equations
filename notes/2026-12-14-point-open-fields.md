# 14 December 2026 · Parameters in the earlier positions

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md) · first drafts on `54d0b00471fd858661c5713b5ac1213975ed3e70`

Try extending the argument of C156 to p q R(x),
where q is another outer parameter or p itself.
Ordinary uses of both p and q must remain legal,
including p p and p (ηq) and partial spines.

## Isolating an open operand

Suppose both p and q are to expose a lambda.
Can one replace p q and p (ηq) by a common new
value in a normal comparison at Simple X, subject
to expanding the remaining bare p and q just once?
Take the marker A and detector P of C155. Insert

    p = λt.f t (v (P(t)))
    q = λt.g t

with only the first assignment if p=q. Apply
C155 before splitting v, to give f A and g A
respectively the values λb.A A and A A. At a path
encountering a bare p or q, the marker supplied
now allows the path to continue. An external name
reached in any other position must still cause
failure. Check this when P uses both ordinary
and already-tested data, including assignments
to local variables in repeated subterms.

It suffices for *successful* ordinary operands
to be free of external names other than p,q.
After projecting data and drawing the selected
packets, their arguments are then fixed normal
syntax on the chosen parameters, independent
of ambient locals. In particular distinguish
the packets with operand ηg from all others by
lifting a join, even when packets are nested.
The proposal needs only success at q and ηq.

## Rigidity and longer calls

If d_p d_q exposes a lambda and d_q is rigid,
then d_p itself exposes two lambdas by lifting
through the rigid argument. At any such p it
should suffice to permute the first two fields
before splitting at the closed R°. Missing
fields are completed by the allowed expansion.
At p of order one split at each active q first.
Calls with d_p d_q rigid can be left to the
obstruction theorem. Check the βη comparison
separately at all parameters expanded to two.
The case of an arbitrary earlier term may require
a version of this dichotomy for the term's own
operational head, with its free names repeated
among other fields.

## Related candidate model

An independent approach at order one considers
only neutral normal first operands on individual
variables, without a. If X z is rigid unsolvable
and retains z essentially, a factorization
X z = W(z U₁…U_l) with W independent of z looks
impossible for a nonempty list of normal U on z.
By C115 at width one the displayed argument must
produce a selection. Use the factorization twice
with a constant function giving the whole rendered
packet as the second filling. By C126 the selected
name cannot be erased after application of W.
Try to cut back every relation X S = X T V₁…V_l
to a generic presentation on one variable.
Repeated variables in several inputs require
a different analysis since a proper presentation
may only hold on a diagonal.

## Simpler detector

Use retaining Church tuples A,B of widths N,2N
with N much larger than the original syntax.
Use p=λr.f r (v (r A)), q=ηg if different.
At g A substitute B by C155. For p=q instead
give f A the value λ_.B to ignore the extra
test field. Apply C155 once more at v B to
supply a Boolean for the projection on f.

In the ordinary traversal test t A. A local
head replaced by A cannot acquire the 2N
matching fields of B. At a marked call the
long binder count and final retaining head of
B should force t to be q or one of its finite
η-expansions. A closed anonymous function
returning a constant in place of B would fail,
as its η-long inputs might be arbitrary terms.
Here one can inspect the literal fields of B.
Lift the final join to separate the first two
forms together from all longer expansions.

## Correction and further reduction

It is not enough to count binders to identify
all t with t A=B. For example t=λs.q (ηs)
passes the test on an abstraction A. Drop the
claimed classification. It suffices that any
external name besides q survives in t A.
Use just one retaining marker, set B=A and
use C155 to separate v A. At a g A replacement
the operand is already closed. At an f A
replacement the additional test is a copy, and
the original operand retains all source names
apart from q and the assigned locals. This
argument also covers arbitrary nested η-expansions
inside t. The final packet criterion is literal
equality after projection with ηq. That criterion
does not involve the assigned marker.

## Longer parameter words

A second idea avoids deciding a whole prefix tree
at once. Work on the normal equation at C, with
a current tuple of arbitrary readings d. Keep °
fields as marked literals. The desired second
reading changes just those fields to *. If an
occurrence is accessible at position i (the
operator exposes i lambdas), permute that
position to the front and apply C155. Give the
fresh head the intended reading with * supplied
at that field, curried on the earlier fields.
This discharges the mark. Work at the earliest
accessible position, also permitting a closed
literal or an active parameter as pivot.

An earlier parameter q can itself now be an
expansion. The permutation at p when p=q puts
its arguments in permuted order. Try splitting
an operand λx₁…xₙ.g x_(σ1)…x_(σn) by testing t A^n,
using C155 at g A and v on the resulting normal
marker packet, and lifting the join. Invert each
permutation using a fresh head. The raw data then
only undergo ordinary finite expansions at p,q.

If no eligible pivot exists before the last mark,
all fields through the operator's available order
are rigid. The remaining prefix is rigid by
lifting through them. Use a common z per remaining
marked field in a βη test, leaving the ordinary
readings intact. Erasing whole rigid prefixes
through the last mark on each spine implies
erasure of these **field** variables, which can
then be transferred to the second side. The
test with all remaining marks at ° is already
known by the initial computation. This strategy
avoids assigning a separate fresh variable for
every possible blocked word after expanding all
rigid parameters, so collisions between a rigid
q and its expansion would not matter.

## Outcome

[C157](../research/claims/C157.md) uses the one-marker
method and the final literal match. The self case
permits arbitrary permutations of the supplied
variables. At width one the grouping of q and ηq
is necessary. [C158](../research/claims/C158.md)
verifies the least-position argument including
self calls and intervening parameters. Independent
review supplied a counterexample to switching at
all exposed prefixes for arbitrary earlier terms.
The example still has a rigid obstruction after a
short β calculation. Can one change the stopping
test to recognize those residuals?
