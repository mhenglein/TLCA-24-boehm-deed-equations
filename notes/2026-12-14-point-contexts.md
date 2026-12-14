# Can two tests in arbitrary contexts characterize recovery?

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · local base `6ddb6f905374ef3c00b55adcbcfac6c50ccadd65`

## Proposed Π⁰₂ condition

Generalize [C079](../research/claims/C079.md). Let D(a,k,p) be
an equation between two terms in at most those three free names.
Its two sides may differ arbitrarily. For any such equation with
the finite certificate below, require

    D(X,ηu,u I)  implies  D(X,ηu,w)

at distinct free u,w. The reverse direction always holds by
substitution. A failure consists of a finite certificate, one join
and one denial of a join. For a correct arithmetical upper bound
it remains to prove that **every** nonrecoverable X has such a
failure. No converse is known.

A certificate for a side U consists of a β-normal term V(a,z,p,h),
in which h occurs only as data, and an open conversion

    V(a,z,p,h) =β U(a,λd.z d (d h d),p).

Here “only as data” means that no occurrence of h is the function
in an application. Check syntactic β-normality after replacing h
by I without contracting anything. The condition is sufficient to
insert any normal h and neutral normal a,z,p. A normal U using k
only as data always works. Some uses of k as a function also work.
For example U=k p gives V=z p (p h p). In contrast k I evaluates
to z I (h I), where h is in operator position. Ignoring this syntax
requirement would make the test k I = p rule out every candidate,
including rigid ones.

## Plan for necessity

Follow the proof of C079 in five steps. Keep the β-convertible
syntax V for submitting normal bodies and the arbitrary term U
for semantics. Do not assume that the program supplied as a delay
can be inspected by the input.

1. Show substitution and congruence on U and V. Check the finite
   certificate suffices to keep all concrete templates normal. Show
   that the interpretation with two marked calls extends from
   [C076](../research/claims/C076.md) to U by simultaneous substitution.
2. Insert the delayed literal of X in both certified sides, abstract
   z and take p = z I a. If the resulting normal identity holds
   at closed A, then A =β X or D(A,ηu,w) holds on independent names.
   This implication does not need X to satisfy the law, but the law
   makes the identity true at X.
3. If the two tests differ, the marked instance at X recognizes
   h I = P on arbitrary h,P exactly as in C079. With a normal delay
   of T use V with a=X, h the delay, and p a fresh w. The equality
   agrees at w=z I T and fails at w=z I S for every S ≠β T.
   Interpolate using [C078](../research/claims/C078.md), then abstract
   z,w to obtain a normal side and one invisible alteration.
4. Use C006 to obtain two instances of the alteration, agreeing on
   all closed substitutions and disagreeing at the free tail. Delay
   the alteration before inserting its arguments. Put the two
   comparisons after the guard under the b head. Check the actual
   normalized tests, both orientations at free b, and all closed
   A,B including those that convert to lambdas. Use C072.
5. For sufficiency, examine replacement models for true equations
   under binders. Ground data alone need no open rule (C070).
   Analyze which correlations amongst the occurrences of each
   arbitrary bound head can be split by the proposed condition.
   Independently try to construct a counterexample. A proof of
   necessity, even for the full certificate class, does not settle
   the individual complexity problem on its own.

## Outcome

[C080](../research/claims/C080.md) verifies necessity. The
certificate class turned out to be equivalent to just the
β-normal sides with k used as data. A candidate has to pass a
[Π⁰₂-complete test](../research/claims/C081.md). Even the smaller
family used for the lower bound is Π⁰₂-complete, yet the identity
candidate passes that family and fails the full test.
[Q008](../research/questions/Q008.md) isolates the missing converse.
The [review](../reviews/point-contexts.md) covers the new
formal sources and their links to the two ordinary claims.
