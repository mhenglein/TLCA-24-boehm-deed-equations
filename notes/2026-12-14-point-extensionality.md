# What a hardness reduction must encode

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md) · base `b48848b1915295b2aec025a736961200d1ddaee0`

An independent attempt suggested a general barrier to the
r.e. merger reduction. Check whether it applies to C084 or
only to a different property. Given e enumerating Wₑ, let
Xₑ be computable and suppose every original normal-equation
bit depends only on Wₑ (or its equivalence closure). By
Rice–Shapiro each positive bit is the increasing union over
finite subsets, while Point is closed under such unions of
vectors. Check also effective families on traces, in which
bounded finite approximations are dense but a negative bit
may fail to extend to any bounded approximation preserving
that bit.

One way around this barrier in a purely abstract model would
assign Dᵢₙ constantly true at all Xₑ and Fᵢₙ true precisely
if the n-th total computable stage sequences for i and e
ever differ. Let Dᵢₙ and Fᵢₙ have the same observations
precisely when i has its n-th column unbounded. Then e
has a failing pair precisely when its own column is
unbounded. The key question is whether normal equations
can implement both parts at once while controlling all
other equations at good Xₑ.

A further suggestion for testing active arguments is the
following. Take D(a,k,p₁,…,pᵣ) with passive k and no a,k in
the distinct normal Zⱼ for the calls k Zⱼ. Assign the other
names small in the two classes S,G of C088. To try singling
out the unsafe arguments at Simple X, take N greater than
all sizes, T = λ^(2N).I, P₀=T and

    P_{h+1} = λd₁…d_N.c d₁…d_N (v d₁)…(v d_N)
                        (d₁ P_h^N)…(d_N P_h^N).

Substitute K = λd.q d (d P_H^N) for k. Seek to prove the
normal form of Z P_H^N contains a C085-selected call of v
iff Z fails S. At probe-on-probe the pair (j,i) decreases
to (i,j−1) when following the recursive fields, and a zero
probe absorbs arguments. After splitting v, interpret the
exceptional q Z L as a new variable when L differs from
Z P_H^N. Check scope, passive fields, and stability
under substitution before using this argument.

## A stronger test for proposed reductions

Suppose all good inputs go to Point and S is any Π⁰₂
necessary condition for Point. Try slowing down the original
column enumeration by a self-referential clock that needs
a witness to S at its own resulting candidate before moving.
If it stops, the resulting columns are all finite so the
clock must restart. This also applies to primitive recursive
stage functions under finite repetition of each global stage.
In that version do not evaluate the universal primitive
recursive function within the slow index. Specialize the
given expression for the input e at a primitive recursive
clock. Use syntactic self-specialization with the original
fₑ as a subexpression. Check restrictions to promised
families and distinguish preservation of the whole Point
predicate from invariance of a single bit or discrepancy.

For any one fixed observationally equivalent pair take S
to be the corresponding implication. Thus any discrepancy
invariant under stuttering is impossible. This goes beyond
the finite support argument. It permits reindexing any
successful hardness reduction into the Simple class using
C081. It would not follow that a counterexample to
Simple ⇒ Point suffices for hardness.

## Redundant computation, revised plan

Use [C071](../research/claims/C071.md) with node operation
J [t,t Lᵤ I] and ordinary tags. Cancel the first field to
see whether the second is invisible to **all** original
normal comparisons, including partial applications. Use
b(a I) as a fixed residual and compare its properties with
those of U. Implement repeated generation by a two-stack
search with an optional output and nonemitting commands
activated on the last argument. Every stalled transition
then has just one redex at every step. See [C111](../research/claims/C111.md).

To encode persistence instead, emit independent cells
indexed by j,k. Cell j,k should keep a frozen literal Fⱼ
if no later event occurs in columns 0,…,j after stage k.
Use a rigid machine still searching for a later event as
operator on the eraser λx.I and that field. It is crucial
that failed searches still have cofinal checkpoints without
Ω. Otherwise an incidental computation might make a forbidden
literal permanent. On the bad side infinitely many cells
with j below the bad column may survive. They must all use
one of finitely many literals. Add an independent recurrent
generator with no persistence of its own. Test whether
this makes the conjunction of the two necessary conditions
Π⁰₃-complete under the same promises.

## Testing universal emission

Take a normal context O(a,t) with t only as data such
that O(X,t) =β J(t T₁ … Tₙ) at free t. First try
a nonconstant λ-context J. Consider all values U(X,T)
of neutral normal bodies. A head form would allow
a continuation directed to I. Compare with I using
a fresh head z in a call to the given context. Try
[C085](../research/claims/C085.md) on z. Then search
for equality with a machine knowing its own syntax,
returning I on a match. This approach should work even
for a single interface that merely compares two results
and separates the diagonal from independent names.
Check carefully that comparing two independent names
is needed. A test of closed representability can remain
undetermined by these arguments.

## Results and limitations

[C111](../research/claims/C111.md) proves Π⁰₂-completeness
of repeated generation. [C112](../research/claims/C112.md)
proves Π⁰₃-completeness of persistence of every frozen term
even under repeated generation. The tests have those
complexities within one recoverable original comparison
theory. Hence using the conjunction as a witness to failure,
or testing the candidate's own generation as a proxy for
its residuals, would give false conclusions.

[C113](../research/claims/C113.md) verifies the clock and
the stronger invariance barrier. [C114](../research/claims/C114.md)
gives the simultaneous rigid omission. The methods use
ordinary computability theory, including self-specialization
and the finite intersection principle already used in
[C109](../research/claims/C109.md). See the references there
and in C113. No claim to priority is made.

The abstract timing example gives a check on the scope of
C113. Its discrepancy occurs exactly when an unbounded
column has the same trace as the specified column of i.
A delay changing that column moves the witness. Whether
there are **actual** equations with the required original
and observational behavior remains open. In particular
the available constructions do not force a relational test
of closed representability at all solutions of a positive
law. Can an argument involving several different calls to
the same parameter force that test? Investigate the
small/general distinction above.
