# 14 December 2026 · What can reach the head of a free call?

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md) · base `54d0b00471fd858661c5713b5ac1213975ed3e70`

## A boundary of application induction

Try to use [C148](../research/claims/C148.md)
for unguarded x, even if it occurs only as data.
Independent review proposes the reader Y merging
all classes with closed representatives as in
[C083](../research/claims/C083.md). For example
Y I=Y x holds on all closed x. One side of the
assumption already omits x and the criterion
does not follow. Check a two-sided version at
Y or λs x.Y [s,ηx]. Is failure inevitable even
if both sides have an essential x occurring only
as an operator of an application?

## Restricting the possible arguments

For an arbitrary normal term M(a,h) consider its
value at Simple X. If every remaining h is at a
prefix h W, where W is a fixed long closed normal
term, compare M(X,h) with M(X,λ_.h W).
The comparison holds. Substituting a one-argument
probe and splitting gives independent heads if
W can be separated from every original argument.
The simplest W is λ^N.I with N above the syntax
size of M. In particular arbitrary active uses of
h are permitted.

A different approach works for all the first
arguments being solvable with a head bound by
their own lambdas. Use the common list A of
[C051](../research/claims/C051.md), large enough
for all of these arguments and for source syntax.
Compare M(X,L) and M(X,R), where

    L = λu.q u (v (u A))
    R = λu.q u (v I).

At a reduct with only those first arguments both
detectors agree, recursively. Normalize at a still
free. Split v in the comparison. The right side uses
only the selected interpretation. The left gives
precisely the split of M by [C085](../research/claims/C085.md).
Test both directions and whether passivity of h in
M is even needed. Such a criterion would be internal
to one residual and independent of an assumed
equational induction. It needs to address the
empty set of h occurrences and arbitrary binders.
Probe tests need not compute the head of any
unknown after X is supplied.

## Other proposed approaches, to check

With x in second position p L x, a possible
substitute for the split uses several first
argument probes keyed to the βη class of L.
This was proposed independently. A path through
a finite normal tree records the head and the
difference between the number of binders and
the number of children, padding missing children
by new locals. Try encoding each visited binder
by a wide marker whose final extra field expects
a receiving function. When counts match, a test
places the receiver at that position, selecting
the next child. On mismatch a spare marker or a
neutral variable lands there instead. Use C085
from leaf to root to recognize an entire path.
Important risks are repeated ancestors, saturation
of a marker and partial calls at arbitrary terms.

If d exposes one lambda, calling it on two
η-equivalent arguments can produce different
orders. Take d=λu.u k with k rigid, L=λx y.x y
and its short form I. Then d L=βηk in the sense
that the result is β-equal to the one-step
expansion of k, whereas d I=βk. Activity would
have to be tested at the **short** form.
This is a proposed route and a control, not a
claim for arbitrary second positions.

## Splitting on finer observations

The one-step C085 selection can test a set of
head profiles (j,l−n), with n binders, head at
binder j and l children. An independent proof
puts marker λ^(3dj).I on binder j and applies a
further 3d² fields after the first d arguments.
The index of the first field seen by I recovers
the pair. The class of attainable profiles in
a reduct has a least element by confluence.

A more general detector should recognize **any
finite list of closed normal arguments**, despite
other arguments containing external heads. Follow
a finite path as earlier, giving a distinct marker
to every local binder. A marker takes L fields
and a continuation b, then returns b [id] w₁…w_L.
With d larger than the original binder and argument
counts, apply d such markers then L handlers. The
handler receiving the label knows the difference
between binder and child counts. It discards later
handlers and checks the expected head, returning
false on mismatch, true at the end or a further
path test on a chosen child. Unassigned heads abort
by a neutral head, harmless since the eventual
test is for selection by C085. Combine the tests
by a decision tree on the same u. On matching a
finite class of closed arguments, return I. Use a
neutral variable r on failure. Check every use at
a variable, in a copied test, at a partially used
marker and at an actual bound head. Compare
[C014](../research/claims/C014.md) on two passive
names and its different scope.

After C085 changes the selected head to w, all
w are in literal w T for closed normal T. Remove
these packets by lifting a join. This can assign
independent values even when T and T′ coincide
under η. All other uses of the original head have
just a common one-step expansion at bare uses.
Test this both as a rule for residual equality
and as a way to iterate guard splitting on an
entire trie of closed literal prefixes. Earlier
prefixes must expose lambdas if a later one
does. At a blocked leaf take the actual rigid
prefix as the operator witnessing C152.

## Exact closed arguments and a trie

Independent review suggests omitting all binder
labels. Test for a closed normal operand by a
bounded traversal of every child. Check exact
equality *after* projection, when only literal
packets remain. This handles I and λx y.x y even
though no η-respecting head test can tell them
apart. Compare path tests evaluated by actual β
steps with free-variable analysis on syntax,
including failure at an external head and the
distinction between a local and an outer binder.
For profile tests use the ceiling d on both
binder and child counts. Verify the indexing
by β-reducing the full list in small examples.

Consider a sequence of closed or unary fields
on a single spine p T₁…Tₖ, through its last use
of x. Allow a designated prefix to be an initial
segment of another at the same p. Build the trie
at the long tuple of C153 and split only while
the operator read at the high expansion exposes
a lambda. From the first stopped edge onward
the high operator is rigid. At a stopped path
mark the entire prefix through the last unary
argument rather than the first failure. The last
argument is then obstructed. For the separate
βη comparison split the whole trie and restore
every raw value, including a shorter mark, up
to enough η to expose a lambda. Check carefully
that dormant uses do not change and that no
unmarked literal collides with a distinguished
word. Test the words (x), (x,I,ηx) and (I,x).

## Outcome

[C154](../research/claims/C154.md) and
[C155](../research/claims/C155.md) give the two tests.
A single marker and exact packet comparison suffice.
The profile test sees only a bound head. At λz.z b
it succeeds for the profile (1,0) but the closedness
test must fail. A profile test alone cannot implement
the precise packet extraction. [C156](../research/claims/C156.md)
applies the second test along whole spines. An exit
at a shorter word can traverse additional closed
edges. Reapply those arguments in the βη comparison.

These tests concern **all** surviving occurrences.
In particular they do not address erasing a single
selected use of h I in a term which also keeps a
bare h. Nor do they assume that parameters inserted
by a derivation are normal. At arbitrary such values
an originally open field can become closed. Can one
allow an external variable in an earlier field,
for example p q x, while preserving the mixed
substitutions when p is applied to other arguments?
