# 14 December 2026 · Removing an inserted expansion using a prescribed spine

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md) · base `63a78064d3a6f514cbbc78854545178f33322f01`

## Question and route

The [detector plan](2026-12-14-point-release.md)
can split each pᵢ R(x) at a long closed tuple C,
but x and ηx have the same value at C. Thus
we get independent values only for the classes
of R(C). Independent review verified the detector
including tests of probes on probes. A separate
argument may remove this limitation entirely.

Choose N larger than all the old arities and
consider the fresh packet H=h I^N. Require every h
to be inside such a packet. Add all whole shorter
prefixes as a separate alternative for hereditary
descent. Those prefixes are normal, so an assumption
at h with such a representative agrees by [C105](../research/claims/C105.md)
if the assumption is true on all closed arguments.
This includes arbitrary arguments d applied after
the assumption since these can also receive the
closed substitution.

At a full representative try replacing h **everywhere**
by η^N h. It makes no difference to the representative.
The expanded instances R(η^N h) are determined by
R(C) up to β if C takes N inputs followed by a tuple selector
(order N+1).
Each still contains an h with a trailing local variable
in the first N arguments, hence fails the packet test.
Use the C149 proof with these classes at each guard,
classifying the d **after** expansion.

The remaining risk is reflecting equality from the
expanded instance on one side to the original. Track
expansion steps using a relation allowing p to expand
to λz.q when p has head h with k<N arguments and
p z is already related to q. A parallel step on the
expanded side has to simulate a parallel step on the
original. When a leading extra binder meets an argument
we can idle on the source application after reducing
its two children. Inside the added binder reduction
cannot remove the fresh final argument. A surviving
added binder would force a local as one of the first
N arguments to h. This cannot occur in a full reduct.
Formalize this inversion and the use of [C148](../research/claims/C148.md)
to transfer a proof on T(h I^N) to free truth.

The conjectured extension treats a fixed finite
family, only the names x free within each R, and
closed Simple X. Cases to attack include x and
ηx together, nested x x, λz.z x, excess arguments,
and apparent tests created just by partial probes.

## Outcome

[C151](../research/claims/C151.md) verifies the
expansion argument for any depth. The shorter
prefixes require only two closed samples by C105.
[C152](../research/claims/C152.md) checks the
conditional theorem for the entire derivation.
Use the normal form of each expanded payload. The
raw substitution can contain new redexes. Taking
N strictly above the argument counts gives a
trailing local in each expansion. Using N arguments
without a further selector would not give the
intended tuple code.

[C153](../research/claims/C153.md) proves the
ordinary instantiation. The detector proposed in
the preceding note can use **two** tests per input.
The short calculation with only r identifies a
long head. The recursive test finds one underneath
any number of source binders and local heads.
Use induction on the sum of indices for the
probe-only calculations. A path of genuine source
calls has strictly smaller length than the initial
positive index. All renderings of a designated
prefix agree under the different local assignments
because x was the sole free name in its operand.

For x and ηx the resulting marked packets agree,
as required. Independently replacing them could
make a literal true equation false. For x x the
first x retains the rendered value of the second
in its tuple. For λz.z x it is necessary to reach
the occurrence of x by assigning the bound head
a probe. Extra arguments do not change a marked
prefix. The construction cannot justify such a
path through a free head different from x. This
leaves calls with exposed local or candidate names
as a distinct question.
