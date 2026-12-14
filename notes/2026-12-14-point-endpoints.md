# 14 December 2026 · Testing negative equations at overlapping positive arguments

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md) · base `b8c2d209c6b1638caed1fa5b6ec8b9f6ba1d0822`

## Target

For the first equation of [C163](../research/claims/C163.md),
does actual inclusion imply original truth at Simple X
for **every** negative comparison? Seek a result on all
normal negatives even when the closed solutions of the
positive have much harder common consequences. The two
comparisons used in C164,C165 always agree at Simple,
which does not address this quantifier.

## Proposed route

For each law X P(z)=X Q(z), keep a simultaneous
projection of the common parameters in both endpoints.
At any input t take its projected parameters Z and
use C074 to generate the finite equivalence on actual
terms from the pairs P(Z),Q(Z), retaining the parameter
vector in an outer tuple under a rigid tag. This is
a closed solution. Work first with Church tuples of
neutral fields. At a real crossing each visible argument
must present a tuple with the right arity, with fields
independent of the local binder up to β. Transfer that
independence by induction on node depth. Do not assume
all projected computations normalize.

* Single edge. Apply C116 to **both** endpoint lists
  jointly. Every field at a crossing has a smaller
  display, even if an operation on the common parameters
  diverges before substitution into the equation. Pass
  through symbolic normalization as in C118.
* Several edges. A chain can require intermediate
  undisplayed fields. For words on closed operands mark
  every class represented by a visible field, propagate
  through neutral heads and apply C155 separately on
  every active prefix. Defer assigning class values to
  avoid accidental syntactic collisions. Check invisible
  nodes, multiple parents, repeated uses and cycles.
* Try to handle further systems where some overlap
  occurs through undisplayed expressions. C116 with
  the visible limits alone does not bound the orders
  of invisible classes. e.g. variables u,v may have
  normal displays λx.x x while u v at that header
  need not have a display. A further trial can be
  made with explicit classes of applications on
  variable parameters. Requiring normal forms for
  all intermediate expressions would miss C163.

Check literal root, vacuity, one-law, and malformed
tuple cases. Compare to C089, C090, C117, C118 and
C160. Test the chain at small assignments and have
the argument reviewed. Keep the separate problem
of forward inclusion with **both** a fixed equation
and a fixed shared side distinct from this transfer.

## Repair before recording C166

The first attempt used induction on maximum depth
of unary nodes in the two displays. A dependent
field in C116 normalizes symbolically, but this
can **increase** that depth. Applying λx.N(x)
to N(I) produces N(N(I)), at widths 1 and 0.
The asymmetry of C118 avoids this problem for a
switch with identical retained fields. It is not
automatic at two different endpoints.

Two independent restrictions suffice. First allow
arbitrary neutral fields, with a constraint on the
compared displays. Below any node, inner nodes do
not depend on intervening binders. They then act
as opaque constants when normalizing an expression
on the fields. Secondly, seek laws on which arbitrary
negatives work. Words of closed operands need no
such normalization at all. More generally examine
the C116 cores with only internally headed operands
on the external spines. Active operators there must
fail G or be exposed to fresh local variables alone.
Check this against cuts that consume a head as a
proper prefix, and against multiple applications.

## A larger induction

A second reading suggests closing the child relation
of each N on **all** the G expressions needed on its
own tuple fields. Lexicographic induction on ordinary
tree size fails. Instead seek a well-founded relation
of immediate premises, using strong computability
relative to good displays. Require a small display
to normalize on every list of good arguments to
another good display. Substitution by small displays
cannot turn an arbitrary input into a Church tuple
headed by its own binder. Prove this before the G
argument. Allow countable branching so the choice of
field computation can depend on the crossing. Require
one visible node per field computation. Do not freely
mix fields of two different nodes in this induction.
Test finite systems with no proper overlap between
the nonletter neutral fields modulo η.

## One last field

Next test X[y,T(y)]=X[y,U(y)] with the same full
header and one extra neutral field on either side.
At a width profile where the expanded fields differ
but some field fails G, look for erasure of the
whole last coordinate by C116 and C102. Otherwise
use the actual orders of the displayed header.
Coincident expansions already agree at that header.
All remaining computations should pass G and hence
decrease the new C168 rank. Check both necessity
and sufficiency of the finite profile test. Also
check whether a reader can decide all open consequences
in the second branch. Avoid treating the erasure
branch as a literal rule on *all* selector-dependent
inputs.

## Eliminating one-sided fields

For a **single edge** the difficulty in mixing free
slots from opposite ends disappears if each active
free slot occurs as a whole field on both sides.
A possible way to enforce this is to pass to
hypothetically huge widths where every dependent
application eventually becomes free. There a
one-sided direct slot erases. Return by C102 to
the actual dependency expressions, with a fresh
name for any occurrences of the slot *inside*
other fields. Reinitialize by initial marking
on the remaining expanded cores. Iterate, strictly
decreasing the number of active positions. Test
the private-occurrence argument after an old
free name loses its last direct representative
and other fields are still constrained by it.
Independent review arrived at this same method.

This need not settle several laws. Erasing a
one-sided field can create a wildcard at a
junction. It need not have an available display
for use on the next edge. Keep these possible
existential conditions distinct from actual
equalities of the visible tuples.

## Erasure positions among arbitrary headers

In the bad branch of the one-field test, investigate
the common theory at Simple solutions of the
resulting full erasure. C103 treats fixed fields
without the selector and independent wildcards.
To retain arbitrary fields, detect when a field
captures the selector or any later binder. A
partially applied selector can store a test
argument as well as every supplied field.
Check this even under nested uses of the same
reader and avoid applying a finite-list result
to an infinite comparison set.

## Result

The fixed premise of C163 transfers all negatives
at Simple solutions. The closed-word construction
[C167](../research/claims/C167.md) propagates only
through visible neutral representatives, and uses
C155 elsewhere. [C168](../research/claims/C168.md)
repairs the depth problem with a well-founded
relation on displays. [C171](../research/claims/C171.md)
handles any one projected law of the stated form
by eliminating direct positions before restarting
the description on the surviving fields. C169
and C170 also treat certain arbitrary finite lists.

For a single extra field the bad-profile test
and tuple erasure decide common original truth at
Simple solutions. See the [procedure](../experiments/point_endpoints.py)
and [bounded checks](../tests/test_point_endpoints.py).
The transfer uses only the explicit positive
assignment and the actual sharing of markers.
No inclusion algorithm for arbitrary encoded
equations follows. The individual complexity
question remains open. Next investigate a path
with an intermediate invisible field which one
side ignores and the other needs in a compound.
See [independent readings](../reviews/point-endpoints.md).
