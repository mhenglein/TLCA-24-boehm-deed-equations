# 14 December 2026 · Removing the size bound on switch consequences

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md)

## Question and route before implementation

Does a single closed deed test all common normal consequences
in [C118](../research/claims/C118.md)? Allow an arbitrary
computably enumerable system, including the empty one. With
no premise the order of the candidate must be stated separately.
Distinguish the number of switch data fields from the exact
common input arity. Use β equality throughout.

1. Prove an exact stream quotient on *open* λ-programs in Lean.
   [C070](../research/claims/C070.md) uses compiled closed
   enumerators and a fixed dispatcher. Instead carry two
   independent stream operands in both recursive commands.
   Track their β-classes on every branch of the weight proof.
   Check loss of synchronization after arbitrary reductions,
   especially divergent arguments and self-reference.
2. Test whether two arbitrary open programs agree at *some*
   Scott numeral. Enumerate two kinds of edge. Share a label
   only on equal indices and equal outputs. Separate both
   endpoint classes by a β-stable predicate if they never
   meet. Require one pair of fixed closed operators. A separate
   pair for each open instance would not justify substitution.
3. Use that test to take the disjunction over all finite
   descriptions reached in [C116](../research/claims/C116.md).
   Remove the excess-order alternative. Check finite orders
   again at the display being compared. An infinite premise
   list must not entail by an unverified compactness step.
4. Read the result back on actual encoded equations. Test
   the extremes of empty and infinite lists, and ask whether
   a candidate can supply its own enumerable profile. Separate
   the complexity of common truth from individual recovery.

A failure of the universal test or of display reflection
would leave C118 intact. It would require a specific
counterexample or a missing implication here.

## Stronger test and falsification plan

Try one fixed binary reader for *all* systems, allowing
even the number m of data fields to vary. Give the first
argument the format [code,m data slots], the second the
switch selector. Introduce a test for each tuple shape
inside the countable disjunction. In a successful match
on a display, prove syntactically that the first argument
has that shape, including the leading binder. In particular
a child that represents a data slot must not depend on
that binder. Check this by preservation of free names in
display equality, including for I,L crossings. Otherwise
one might accidentally accept captured locals. Read a
normal comparison by parsing calls, abstracting missing
arguments, replacing nodes and wrapping either side once
to restore neutrality.

Test sharpness with the family (x,x nᵢ). At the bare
variable x the order is zero, so neither extra expansions
nor other indices should add an acceptance. Put a dummy
law at a reserved index to keep the system nonempty.
Check both general c.e. membership and inclusion of the
resulting common theories. Keep the restricted lower
bounds separate from the index set for individual recovery.

## Complexity check before implementation

For the independent-index family also check the whole
comparison theory. If the first data field is neutral, the
second must equal its application to the exact numeral
of a premise. If that field is an abstraction, the
width-one test should free the other field. Try proving
that all bits are computable from a fixed finite set of
membership queries per input, with no dependence on
the enumeration times. Consequently equality of any two
of these theories could be tested by just the explicit
laws. Conversely a missing index might be detected even
by a whole η-free input at any arity. Keep the first
candidate fixed with the full set and vary only the probe
in that lower-bound check. Compare the result to C113
before drawing an inference for individual recovery.

## Results

[The stream theorem](../research/claims/C119.md) implements
both fixed λ-operators in Lean. [C120](../research/claims/C120.md)
settles the unbounded question, including compactness,
by ordinary argument. No term enumeration at a changing
limit has to detect a final bound. [C121](../research/claims/C121.md)
constructs the universal binary version. Its proof uses
the tuple reconstruction equation to rule out noncanonical
inputs. [C122](../research/claims/C122.md) gives the full
finite-test description and a fixed-candidate variant of
the probe lower bound.

Run `python3 tests/test_point_countable.py` in the repository.
[The code](../experiments/point_countable.py) translates
comparisons on bodies in the syntax of
[C094](../research/claims/C094.md). It takes the width
associated to the code as a separate input. It does not
execute the universal reader. A direct β-check against
the [named reducer](../experiments/open-inputs/check.py)
takes a free head a and interprets the old candidate
by λz₁…z_m t.a [nₑ,z₁,…,z_m] t. It compares substitution
and wrapping to the new syntax. All 63 cases returned
true, including partial applications, excess arguments
and local binders. These use widths 1,2,4, exact arities
1,2,5 and a limit of 200 steps. An exhausted limit is
inconclusive and fails the test.

The [remaining checks](../tests/test_point_countable.py)
include each subset of five indices and each of the six
membership queries including the reserved index. All
192 cases passed both the passive and normal tests of
[C118](../research/claims/C118.md). For finite requirements,
test arities one and three, all subsets of four indices
and constant false. Check closure, normality and absence
of η-redexes with the independent named syntax. Compare
with the width procedure over all 16 models, including
eight further comparisons with nested or partial calls.
There are no random seeds. Recursion limits and memory
can restrict larger Python inputs, particularly large
unary codes.

## Related results and boundary

Rechecked [Statman and Barendregt](https://doi.org/10.1017/S0956796899003548)
on closed partitions. See [the earlier comparison](../sources/README.md#whole-set-question-checked-13-december-2026).
A targeted search also returned
[Statman on semigroups and congruences](https://doi.org/10.1016/j.entcs.2016.09.044),
including pointwise representations and finite sets of
fixed points. Neither the abstract of the latter nor the
closed partition statement gives the recovery result
used here. No novelty inference is drawn from that search.

The countable operation does not furnish arbitrary open
parameters from untyped data. For example if A x I
has a rigid wrapper J around the only occurrences of x,
one cannot recover a fresh x as f(A x I) with f closed.
All copies of x remain beneath a rigid wrapper by lifting
reduction through the inert head. Can one obtain the needed
comparison on a finite family by a wider proxy for A,
including uses of the candidate inside its own switch
arguments? Full individual recovery remains open.
