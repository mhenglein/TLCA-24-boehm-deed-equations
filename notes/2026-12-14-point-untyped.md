# Testing the expressive power of the typed readers

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `306f450269b0c1896851ddede77cd7bc48169da5`

## Goal and end-to-end route

Can the concrete small programs of [C088](../research/claims/C088.md)
or [C092](../research/claims/C092.md) separate every pair of
equations that disagrees at a Simple candidate? Test this ambitious
sufficiency claim even at candidates already known to recover.
The ordinary [C087](../research/claims/C087.md) suggests the following
experiment. Use β alone, I = λx.x and L = λw.I. Write

    D(a,p,r)   for   a p p r I = a p p r L.

Test whether every concrete small program A in either calculus
satisfies the following implication on free names x,z.

    D(A I,x,x x)   implies   D(A I,x,z).

Try to lift steps after the substitution z ↦ x x. Prove that
wide and narrow steps both lift without increasing the budget.
Restore the readable term before the substitution. If x and z
are general, show that no restored term contains a literal x x
with x free. Then the substitution has a left inverse on each
side of the intersection obtained from the budget argument.
The semantic value represented by a reader need not satisfy
this implication. It is the concrete program itself under test.

## From a single substitution to actual equations

Let X₀ be the candidate of C087, and Y = λw.X₀. Use bodies
in the two outer names a,b. Under a local x set p=x b,
r₀=p p and r₁=p (x (ηb)). Take the two equations indexed
by i = 0,1

    b (λs.a s) (λx.a I p p rᵢ I) = b (λs.a I) (λx.a I p p rᵢ L).

Check exact arity, normality including the internal expansion,
the two distinct original bits at Y, and recovery by adapting
the row of C087. For B with a lambda reduct, the two closed
equations have pairwise equal sides. For rigid B either
positive bit should give D(A I,u,u u) by cancellation and
x ↦ λd.u. The proposed implication now makes both bits true.
It would exclude every such A even with arbitrary second
reading B and every closed non-erasing A by the separate
first field. The marker decoder should realize every required
row, and every actual probe must give a closed row.

Seek independent review of the implication, of the transfer
to raw and normalized deed inputs, and of the scope of this
obstruction. A positive result would rule out a route to the
converse of Simple. It would leave the converse open. The
next construction would need to allow at least some uses
of general terms in both positions of an application.

## Plan for checking recovery itself

Use the four fields of C087 literally. Give an open expression
a derivation from atoms, abstractions, applications with
non-abstraction operator, and a completed four-field node.
Permit a three-level rank increment at a node to fund both
the test of the operator applied to the argument and the
two fixed constants. Induct on the rank of the first derivation
for reflection under arbitrary injective tag rows reserving
tag zero. In two nodes, transfer the first three parameters
before using the same-parameter merger theorem. A successful
comparison can then use a genuine application if its operator
is rigid. The expansion branch covers the other case.
Parse normal syntax at each of X₀ and Y with intermediate
states for partial saturation. Verify a single exact deed,
the guard, the two opposite bits and the obstruction for all
arities and marker lists. This would also check C087 itself.

## Outcome

[C097](../research/claims/C097.md) proves the proposed exclusion
and exact recovery. One also gets strict inclusion on the
actual probes. The second equation implies the first even with
arbitrary second reading. The checks include a kernel proof
of the earlier C087. The nonerasing-language observation is
ordinary. Try the same guard at a general pattern R(p) paired
with a retained copy of p, using the independent law at
abstractions only when R(p) may no longer have a normal
representative.
