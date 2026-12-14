# From a distinguished path to a guarded implementation

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `7896c789b7faa01f1532ad46059f01a55f07636b`

## Goal and route

The [typed exclusion](../research/claims/C097.md) requires any
universal construction to admit some active terms. For one law
D(X,y,R(y)) with the first slot y used only as data in D, ask
whether the operator y may always be guarded by the alternative
y = ηy in a comparison against R(y). A useful end point is a
single closed solution testing all common normal consequences
at the relevant X, including the case R(y) = y y ruled out
for the earlier small readers. Separate the following two
tests. Use β alone and no restrictions on η-redexes in the
normal inputs.

1. Prove D(X,ηu,w) at independent names, starting from Simple
   and the given law. Try arbitrary neutral R with no a inside,
   then allow a off a chosen path. Treat the sensitive case of
   a on the path separately by the two-field argument of C096.
2. Given the two laws, implement a guarded comparison on
   tuples Pᵢ(p,r) = λj.j p r Gᵢ(p,r) using C074. Put the
   projections p=t π₁, r=t π₂ into the payload together with
   the conditional merger on t of P₀(p,r) and P₁(p,r).
   Merge just when p = ηp or R(p) = r. Recover the retained
   parameters before using the kernel. For normal inputs test
   whether equality across the endpoints forces two source
   arguments to have those tuple shapes, including under
   binders. Induct on maximum depth of recursive uses of the
   candidate, then ordinary size. Check the arity and marker
   transfers and obtain independent proof review.

## Following the first child

Choose N greater than the size of R and D₀ = λ^(2N).I.
Use a fresh c to put K = λd.c (d D₀^N) d for y. With
several free names add their indices at the end. Apply C085
to c. Each selected c-spine can be turned into a long closed
abstraction, leaving the unselected head unchanged. A literal K
is unselected. The first argument on the main path probes
the first child at N copies of D₀. Local names encountered
as heads on that path have received D₀. A bare free name
at this stage also consumes a D₀. Both cases give a first
argument with an internal head. Subsequent rounds should move
selection outward to the original root. Stop **before** erasing
that selected call and choose the new head to make its value
an arbitrary w. Test the precise simulation and isolation of
the passive literals through all intermediate normal terms.
A separate comparison of distinct neutrals may require
information from both sides at once.

## Through a candidate head under a binder

Let x₀=k. Use a normal template Pᵢ(a,x₀,…,xᵢ,tᵢ)
at the i-th binder. Let Mᵢ = λxᵢ.Pᵢ after filling tᵢ.
Test D(X,k,k M₁) where

    tᵢ = x_(rᵢ) M_(i+1)    (i<n),     tₙ = x_r x_t.

All x in Pᵢ are data except for the calls explicitly in the
slots. The parent of i is r_(i−1), with r₀=0. Try the case
where each vertex belongs to a path from the root to r or
t. Each Kⱼ passes the next K's as extra tests to its argument,
one per child, and at j=r adds one fresh long absorption test T.
Mark the call K_t T via C085. At the terminal argument the
sum of the depths of two assigned markers increases by one
on each further call. This should isolate the sole branch
performing the test. A peek at enough copies of a fresh
variable should avoid selecting a call on Mᵢ itself. At
the last equality before a discrepancy, read the failed
test as fresh w and all correct calls as ordinary applications.
Either obtain the outer independent law or use C096's
erasure argument on the inner expression.

Falsify the same claim without the path restriction. Consider
a protected recursive command F(k,z) that unfolds to
F(k,k(λy.B(F(k,z)) y)) with B(u)=Ω I u. The transformation
on its second argument is idempotent up to β, although the
command may retain z. Test whether this can occur in a
recoverable candidate. Verify the restoration argument
independently before recording a result.

## Two retractions and a tape

Try separate decoders for the two endpoints, using
normal patterns P(p,r),Q(p,r) with both variables present
passively. Each pattern can recover its parameters by applying
it to sufficiently wide tuples and then selecting subterms.
The projections need not agree on the two patterns. A naive
merger would change its parameters on moving to the other
endpoint. Instead use C092 with no trailing arguments and the
two projections l,d. Write θ for the parameters, m(θ),n(θ)
for two terms whose equality expresses the guard. Use

    W(t) = [t,m(l(t))]               W′(t) = [t,n(l(t))]
    L(v) = W(Q(l(π₁v)))             S(v)  = W′(P(d(π₁v))).

At a tape vertex recording an original t, the left extension
goes to the Q output and the right to the P output. Compare
two possible centres of a common restored tape. The segment
between them should be consistent in both directions. Verify
that every step between the centres has the form of an
allowed edge, without any well-formedness restriction on t.
For the reflection proof, extract the parameters through
the visible path to passive occurrences. Rebuild a normal form
of the next vertex without increasing the candidate depth.
This would permit arbitrary finite paths and transposition
of two coordinates, beyond the single common projection.
Check separately what happens when an endpoint omits a
parameter.

## Missing parameter

Try the law A(P(y)) = A(P(I)) at P(y) = λk.k y.
An erasure proof is finite. Test whether the same reduction
can erase y if P(y) is padded by enough binders, inserting
a final I in place of the last parameter. If so, every
finite list of solutions implies a common equation at
some padding length. To disprove a finite test for all
common normal consequences, find for each length a typed
reader that exposes the special final I and keeps y only
there. Check separately the two notions of testing with
one reader at a given candidate and with a fixed finite
family for an entire class of solutions.

## Outcomes and next test

The two routes give [C098](../research/claims/C098.md),
[C099](../research/claims/C099.md) and
[C100](../research/claims/C100.md). Each is an ordinary
argument. C100 extends to a list with separate classifiers
for its two sides. The missing parameter behaves
differently. [C101](../research/claims/C101.md) proves
the obstruction by padding and identifies all possible
finite sets of failures on the given sequence.

The failure of a fixed finite list suggests a more local
question. Given finitely many pairs of normal bodies,
can one solution test their common truth at all solutions
of the erasure law? The construction may now depend on
the syntax of those comparisons, with no uniform bound
on their depths. Try marking the first argument of
λk.k y as a place whose value will be erased. Compare
its remaining structure against the proposed arguments
by supplying tuple constructors down one path at a time.

For background on equality below binders the discussion
of [free variables as indeterminates](https://www.mscs.dal.ca/~selinger/papers/combinatory-2up.pdf)
explains a related issue in algebraic models. The claims
here concern finite substitutions in the β term model.
A limited further search on free algebras and the ω-rule
did not identify a general elimination result for these
constrained normal laws. No priority claim is made.
