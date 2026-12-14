# 14 December 2026 · Reading conditions through a rigid output

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md)

## Route before implementation

Consider the open law X (X y I) I = X (X y I) L, with
I = λu.u and L = λv.I. Here the only occurrence of y is
behind a saturated call. A rigid application returning a
tuple under Ω hides y. There is no projection unwrapping
that application. A proposed wide reader making the inner
call an abstraction has a separate problem. It identifies
X y I with its η-expansion even if the latter has a different
switch bit at the intended solution. Such cases must be
tested separately.

1. Implement a **rigid** operation E f z with the unfolding
   E f z = J (E f (f z)), J=Ω I. Use one protected recursive
   gate with f and z as explicit arguments. Prove in Lean
   that two outputs are equal exactly when the functions
   agree up to β and the two data orbits meet at some
   common iterate. They need not be normal or closed.
   Use a counter on the number of exposed J's in the
   restoration invariant. Check disjointness between the
   call and a J application.
2. If f swaps a pair, E f [u,v] equals J applied
   to itself exactly when u=v. The formal pair takes an
   unused argument before the selector. It should still determine
   the ordered pair up to β. Put the payload of a switch
   in the first field, and the same payload at I in the
   other. Let the switch test d=J d. Then A x l=J (A x l)
   should hold precisely when A x l=A x I. Check this
   criterion on open arguments and hence the positive law.
3. Show one exact η-free deed tests all normal consequences
   at the stated solutions. Treat insufficiently and
   excessively applied occurrences independently. Try
   the comparison against the η-expansion. For several
   tests use a product of finite cycles of distinct prime
   lengths. A power with all but one prime as factors
   can test the remaining cycle.
4. Explore the extent of the construction on arbitrary
   positive laws with parameters under the candidate.
   In particular distinguish using an arbitrary closed
   solution from using a Simple one, and the class of
   negative comparisons admitted. Neither a single
   self-reference nor a family of finite tests by itself
   decides [Q008](../research/questions/Q008.md).

## Generalization to finite grammars

Try a finite grammar of states, every state producing
an m-tuple. Each production partitions the m positions.
A group is a neutral substitution block as in C116,
a fixed closed normal literal, or repeated copies of
a saturated candidate applied to a child state and
a final closed literal or independent parameter. Each
expanded production occurrence uses fresh parameters.
There is no bound on depth or number of occurrences.
Only finite derivations are premises.

Represent each child state and last-argument requirement
by a different prime. Test a child by a return after
the product of all other primes. In the reader, compute
the desired tests from the current data and its merged
last argument. The vector at the prime records their
truth by being constant up to β. Check that changing
I to L when permitted preserves *all* tests, even when
the pattern asked for one specific literal. Reject
non-node displays by rigid cancellation. For a successful
match under tags recover a finite derivation by descent
on actual subdisplays. Keep symbolic slots at the
leaves before applying C116. Multiple blocks must be
instantiated generically first to keep the enclosing
equation normal. Only then specialize to arbitrary terms.
Look for a decision algorithm on finite productions and
check it against the earlier single-call and width tests.

## A control slot participating in the test

A simpler generalization would give each child an
independent control, possibly fixed at a literal.
This would miss X (X y y) I = X (X y y) L. Instead use
states for the full list of m+1 arguments, including
the last. The obstruction is that substituting the
merged control in a test may give a different value
than substituting the raw one. For an equation U=V
on all fields, retain two labelled copies (t,U) and
(t,V) separately. If the outer guard on the m data holds,
merge the I and L copies of each label, with two successive
uses of C074. The resulting pair should be invariant under
every required switch while detecting the test at
either representative. Check coincident labels, the
unmerged case, both orientations and nonliteral controls.

Under the tagged interpretation a switch inside a
successful child test must be transferred to the open
solution. Induct on the first display. The switch
uses equality of the child with a changed last field.
After that step the actual descent through its data
fields still shrinks. A changed control is I or L
and cannot itself be a node.

## Outcome and checks

[C123](../research/claims/C123.md) gives the exact
orbit kernel and the independent finite tests.
[C124](../research/claims/C124.md) gives the single-law
result without a Simple hypothesis. [C125](../research/claims/C125.md)
gives the finite grammar procedure and its extension
to enumerable rules. Allowing the child at either
representative of its last argument is necessary.
A child rule (y,y) can match A I L when a separate
production at the start permits the switch on I.

Run `python3 -m unittest discover -s tests -p test_point_periods.py -v`
from the root with Python 3.13.13. Seven tests passed.
[Code](../experiments/point_periods.py) ·
[tests](../tests/test_point_periods.py).
No random sampling or reduction cutoffs are used.

* Rotate the blocks literally for zero through four
  primes, testing every Boolean assignment by stepping
  K/pᵢ times. Independently implement the two successive
  quotients on the six labelled values for three controls
  with two possible field values. Check all 128 cases.
* Test the one-law recurrence on every spine of up to
  five calls with controls in a three-letter alphabet.
  Check partial and excess applications, a free tail,
  a bound parameter and the η-expansion.
* Check twelve depths of the recursive example with
  matching, failing and absent bases. Include a control
  change preceding a leaf match, two independent states,
  repeated children and the neutral block (x,x I) at
  all pairs from a six-term list against C117. Reject
  malformed productions, scopes and targets.

The computation tests finite cases of the procedure.
The proofs of transfer and termination are independent
of these computations. The control-slot construction
replaces the independent-control restriction in the
initial route. Different children sharing a private
parameter are still outside the construction. Determine
whether free parameters can always be separated across
different children, or whether a partial erasure prevents
this.
