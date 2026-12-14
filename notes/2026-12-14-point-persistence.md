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

## Revised route

Use an oriented substitution in place of the independent names.
If one side can avoid B, reduce that side beyond U or V until
B is absent, mirroring those steps in the two equal images.
Only changes b to B are then possible going from that side to
the other one. This permits lifting a reduction avoiding B
on the other side directly.

Work with arbitrary frozen t. Use the pair t (λx y.x), t (λx y.y).
Neither contains the other. For any number m of tails, pack them
as b πᵢ for their m-ary projections. A literal closed nonnormal t
cannot be introduced by this substitution, since b is free and
all proper closed subterms introduced are normal. All reductions
of the image lift. If one original body lacks persistent t,
the two probes b assigned the indicated values should suffice
for every comparison involving it, at every common positive
arity. With both bodies missing t, a single test b assigned t
should suffice. Combine finitely many missed frozen tags by
application. Check directly on the deed encoding, preserving
the first reading, and record whether a pair is ever needed.
Also verify the statement about cofinal complete developments.

## Further route for arbitrary closed arguments

The independent interpolation argument suggested the following
stronger target. Fix D = Ω. For arbitrary M(b), N(b) with possible
extra parameters let S(T) hold when there are ordinary open templates
P(b,x,y), Q(b,z), R(b,z) satisfying the six β identities

    M = P(b,T,b)      N = P(b,b,T)
    N = Q(b,T)        Q(D,z) = P(D,z,D)
    M = R(b,T)        R(D,z) = P(D,D,z).

Try to derive ∀ closed T S(T) from agreement on closed arguments.
For closed rigid K reaching cofinally checkpoints with no Ω and
only λ-exposing proper closed subterms, align marks in a join
at K. Reduce maximal marks from the two readings to the same
checkpoint, so any surviving nested mark becomes coincident.
This gives P. Join at D to transfer the selected positions in
P(D,K,D) to N(D). The Ω and K marks cannot overlap, giving Q.
Likewise R.

Make K a deterministic two-stack Scott machine searching for S(K)
and returning T on success. Give the program code(H,initial selector,M,N)
on its initial stack to reconstruct the whole initial configuration.
The command table H is closed normal, every failed checkpoint of
the form H H q l r has a unique redex. A parallel run of length
i from checkpoint j can be joined at checkpoint i+j using the grid.
Thus the failed machine is rigid and meets the hypothesis. Agreement
at all rigid arguments alone forces success. A closed normal delay
can return any T, so S(T) follows. Need delimit necessity of the
appropriate test class and verify the consequence of this argument
for the exact positive and negative equations. Each finite tuple of
terms can be placed inside Ω applied to the tuple, so if M ≠ N
then both sides must essentially produce reducts of each term.
This does not assert a fixed position or literal persistence for
arbitrary terms.

## Literal generation of arbitrary closed terms

Check [Barendregt, §§8.2 and 17.3](https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/LambdaCalculus/Barendregt1984TheLambdaCalculus.ItsSyntax%2BSemantics.RevisedEdition.pdf)
and [the historical note](https://lmcs.episciences.org/849/pdf#page=17)
on universal generators. Avoid identifying persistence of frozen
terms with literal generation of every term. To force the latter
at every reduct without the machine trick, for any closed T let
L be its normal delay and take

    J = λd h.h h
    H = λh i.i J (i L i) h i
    C = H H I.

Each parallel step out of C is idle or the unique contraction
of H H. The latter leads via I J (I L I) H I back to C,
and can produce literal T before discarding its delay.
Every reduct returns to C by the grid. No proper subterm is
a reduct of C, since H H exposes a lambda and the rest are
normal. C contains no Ω. If M never produces literal C, then
neither does M[Ω/b]. After a join at Ω, find a reduct N′
of N that likewise never produces C. In a join at C lift
both substitutions, allowing marked copies to progress. A
marked reduct at a mismatch can return to C. This forces
a coincident mark on the opposite side, since the lifted
term cannot itself produce C. Recover open β-equality by
induction on the common image. This should give one- and
two-probe tests for arbitrary missing closed **literals**
as well as frozen persistence.

## Can the same two probes detect every omission?

Try to remove the dependence of the two probes on the missing
term in [C107](../research/claims/C107.md). A checkpoint
Cₙ = H H n Wₙ I can both emit any chosen literal in a discarded
field and permanently store the nth frozen term in Wₙ₊₁.
Use a normal delay for each program, keep Wₙ inert including
under the pair binder, and use n in Scott notation. Check that
the only non-idle step at each checkpoint opens H H, so the
parallel grid gives cofinality. In a separate run replace an
old frozen field by a free z. Cofinality then precludes erasure
and inert lifting forces its literal preservation.

Use markers A C₀ and B C₀ with different frozen A,B.
A checkpoint for a marker has no proper subterm convertible
to either marker. The only new case Cₙ itself is excluded by
the left child of each later checkpoint, which exposes λ.
Try the [interpolation](../research/claims/C108.md) argument
at just these two markers. An essential marked descendant will
then force both conditions. Distinguish the preselected pair
from choosing one exact probe on a given finite list. See
[the joint test](../research/claims/C109.md).

For a boundary example, an injective reader can hide a
program in a redundant field. With J = Ω I set
X_U t = J [t,t (delay U) I]. Check that the original syntax
of X_U is stationary, while the single normal comparison
body b(a I) repeatedly generates all literals at X_U iff U
does. Examine the exact complexity of this latter property
using a two-stack search machine with an optional output.
Keep successful and stalled transitions distinct, and verify
that no redex in a stalled cone can generate a forbidden
literal.

## Outcome and limits

[Persistence](../research/claims/C105.md), [literal generation](../research/claims/C106.md)
and the [per-target tests](../research/claims/C107.md)
are verified in Lean, including necessity on both residuals
of the false comparison. [Interpolation](../research/claims/C108.md),
[simultaneous tests](../research/claims/C109.md) and
[the two uniform markers](../research/claims/C110.md)
are ordinary proofs. Visser's finite intersection theorem
is relevant to simultaneous tests. See the references in
the claims. The connection with universal generators is
classical and no priority claim is made.

There need not be an upper bound on the depth of the tags
in every reduct. Apply the injective infinite-order program
of [C052](../research/claims/C052.md), implemented in
[Divergence](../formal/FrontierResearch/Divergence.lean#L260)
to both sides of an open disagreement from [C006](../research/claims/C006.md).
The new terms remain different and agree at every closed
argument, while arbitrarily many lambdas can be exposed at
the front. A frozen term cannot occur in that leading prefix.

Even the entire class of frozen arguments does not replace
all rigid arguments in C108. Use [C070](../research/claims/C070.md)
to collapse the frozen terms together with I to one class.
The equation H b = H I holds on all frozen b but fails on
Δ₃ Δ₃ where Δ₃ = λx.x x x. Every reduct of this term is
the initial self-application followed by zero or more copies
of Δ₃. It is rigid and cannot be β-equal to any frozen term.

The complexity of individual recovery remains open. Test
the role of redundant fields and of intensional dependence
on an index in the hardness direction.
