# What a disagreement in a free variable must generate

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md) · base `b48848b1915295b2aec025a736961200d1ddaee0`

## Question

Let M(b),N(b) be arbitrary terms, allowed additional parameters.
Suppose they differ in β but agree when b is replaced by every
closed term. Must **each** of M,N eventually contain every closed
tag Ω T as a literal subterm, for T β-normal? The target property
is persistence. For each tag there should be a reduct all of
whose further reducts retain that tag. Test whether this requires
agreement on just the closed tags. Try to force survival at
some fixed syntax position and also test different marker
families to determine sharp limits. Compare with the open and
closed instances of the ω-rule.

## Proposed proof and application

Call B=Ω T frozen. It cannot expose a lambda and any of its
parallel steps is idle. Lift a common reduct after substituting B
to reducts U,V of M,N with U[B/b] and V[B/b] literally identical.
At a mismatch one side must be b. The other is B itself, since
no proper subterm of B can contain B. Mark all these disjoint
mismatches with independent fresh names in a common template R.
If each label disappears in some reduct of R, then confluence
erases them all at once. Substitution would give equality of
U,V. Hence some label remains in every reduct. Lifting through
the two fillings then shows eventual persistence of B on one
side and of b on the other.

Transfer to **both** sides using a different frozen tag D not
contained in B and not containing B, and agreement at D.
Persistent B is preserved by substituting D because every
reduction after substitution lifts. Conversely a visible B in
the D-instance was already present before the substitution.
Check this also under binders, including when D is a literal
application and syntax containing the hole might form B.

For individual recovery use [C072](../research/claims/C072.md)
at arity two. A true original equation remains true at
every closed tail. An opposing equation with the same observations
must be true there, but false at free b. The same constraint
holds for each Y that satisfies the first equation openly
and fails the second openly. Seek a stronger application than
a single necessary condition by varying Y through a class
of approximations. A bounded run omitting a tag cannot
certify absence.
