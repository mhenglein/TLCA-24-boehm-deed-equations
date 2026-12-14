# 14 December 2026 · Limits of normal comparisons on rigid terms

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md)

## Target and route

The [preceding question](2026-12-14-point-binary.md)
concerns arbitrary λ-observers of a rigid output.
Separate the restriction to β-normal contexts.

* For finitely many rigid terms seek a finite basis for
  their normal equations. A minimum-height choice avoids
  recursion through an unconstrained replacement term.
  Test strict increase under repeated substitutions,
  first on this theory and then on C130 outputs with
  arbitrary observers.
* To obtain one deed retaining rigid X, compare two
  tag choices, each made before any query. Look for
  a presentation X = P[X,tag] actually using the tag.
  If one exists, an incompatible tag should be safe by
  descending the marked position on the other side.
  Check this against a self-return X = X T. Restrict
  the tags to terms that cannot be applications of a
  rigid operator. Use one packed tag for many tails,
  so each presentation uses just one distinguished tag.
  Include calls under binders and exact normalized deeds.
* The existence of one safe choice does not suggest a
  uniform selector. Try the fixed point X = X B(X),
  where B reads a tail from the proposed solution.
* For comparison with the active case, try to implement
  every hidden return test by legal normal syntax at one
  fixed recoverable X. Check malformed data and extra
  closed readings. Neither exercise is a classification
  of unrestricted X.

## Stronger finite presentation to test

Coalesce equal stock letters first and minimize the
number of nodes in each compound presentation. Replacing
a proper occurrence of another chosen presentation by its
stock symbol shortens the compound without changing the
application root. Thus no chosen compound contains another.
Prove that the theory is exactly the reduction to common
normal form for these finite ground rules. Conversely, for
a syntactic list with that property, issue one distinct
protected gate call per stock symbol. A compound rule
opens to its literal syntax with calls for the stock and
a symbol without a rule opens back to itself. Restoring
leaves by narrow steps must give formal expansions only.
Check parse uniqueness where one side is a command
and the other an application, before using the model
for a decision procedure on finite constraints.

## Outcome

Use node count for the minimality argument. A proper replacement
can leave the height unchanged on another branch.
[C135](../research/claims/C135.md) gives finite ground
bases and stabilization. A rotator of period 2ʳ shows
the length before stabilization has no uniform bound.
[C136](../research/claims/C136.md) gives realizability,
a decision procedure for finite constraints, and
compactness at fixed finite width. [C133](../research/claims/C133.md)
is the Lean result on single retaining deeds.
[C134](../research/claims/C134.md) separates two
selector tasks by diagonal avoidance. The remaining
claims are ordinary proofs. In [C137](../research/claims/C137.md)
a fixed active X makes the comparison test available
in the promised syntax for one stored rigid output.
The guard can refer to an arbitrary computation
because only reduction to I has to transfer. An
unrestricted comparison of two computations at the
tag could merge distinct open terms by C006.

C136 answers all signed constraints on rigid rows.
For arbitrary X, Simple allows saturated outputs to
depend actively on their arguments as in C137.
Even a computable method that found finitely many
rigid readings separately for each finite query would
still need to implement them by a single active
operator on the related open arguments. This is an
issue for a positive law that encodes induction under
application. Can its instances force all closed arguments
without forcing the free instance? The complexity of
individual recovery remains open.
