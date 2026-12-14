# Review of nested calls, guarded implementation and erasure

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `7896c789b7faa01f1532ad46059f01a55f07636b`

These four arguments are **ordinary mathematics**. The
review consisted of independent AI proof checks and the
integrator's reading of the arguments and earlier formal
interfaces. External human review remains pending.

| Claim | Final SHA-256 |
|---|---|
| [C098](../research/claims/C098.md) | `6ce83bf9f137b6a7406962e27a53f433419ec94d1de8d1d404bbf8da8f7c6dc6` |
| [C099](../research/claims/C099.md) | `2b972c6acd61b54631ec5d81cae584ce5504f7c1abe1088aa4b40dd23ca0367b` |
| [C100](../research/claims/C100.md) | `cbf30505d83b9097696d8ba85e70a60f0f1902d9a94315a7b49ffb269ee82c22` |
| [C101](../research/claims/C101.md) | `07f11d18c79caa54bdf20dfa3391a4bb05c8a94acf84f1d5d33fba5bce1b0635` |

## Two independence arguments

The original C098 plan assumed the head of each Pᵢ after
its leading lambdas was a. Review supplied the first field
v b^m which removes that restriction. The condition on
ancestors forces the operator of the final call to have
depth d(r), so it cannot receive T. When Kₜ can call Mᵢ,
r must be deeper than t. Then no binder receives T.
These two observations justify the separate bounds for
m and H. Passing b through a prefix leaves an external
head. Unique assignment concerns a path, with multiple
copies or no occurrences allowed. A discrepancy is checked
against raw references before any markers are interpreted.
A second reading of the full argument and the example
without the path condition found no gap. In particular
the program name is substituted by the gate in its source.
An ordinary typed reading of a free self-application of
two general terms is never needed.

For C099 the number of copies of T exceeds all the binder
lengths on the path. The first field calculation descends
on an original child even though the new syntax can be
larger. Unselected c occurrences keep their heads. At
the last step the selected head discards the intrinsic
arity of the image, preserving all further arguments in
the equation. The tuple selectors have been written out
after review. The equal-arity neutral case only lifts
inert substitutions. The later-child counterexample uses
a rigid displayed argument at every required application
to a possibly non-rigid term.

## One common test and a limitation

In C100 two independent retractions suffice. Every internal
head on the chosen path is a local binder. The two tape
extensions concern fields up to β, with no grammar imposed
on their contents. Competing centres force real edges at
each intervening position. The induction transferring an
edge can increase ordinary size, but both reconstructed
forms are below the initial node depth. Freshening locals
at extraction avoids assuming that absence of a free
variable up to β means syntactic absence. The universal
comparison at (1) ranges over Simple abstraction values.
Applying reflection first to A uses only (2). The
recognizable finite list was suggested and independently
reviewed. A witness to the disjunction identifies a left
selector, and the right retraction then applies to a
genuine right pattern.

C101 uses padding lengths at least two at each simulated
step, including when an operator has several paddings.
Substitution of related arguments handles duplication.
Only membership of a free name matters, so a reduction to
a term omitting that name suffices. The finite-list example
uses normal closed arguments in the actual neutral bodies.
It assumes the first readings satisfy the erasure law.
Review strengthened the example to all finite sets. For
the component at n the two comparisons at any j≠n
agree because the n-th argument of Hₙ there is E.

## Scope

C098 and C099 are implications from Simple using C085
and C096 and the necessary implication of C080 at the
promised arities. No earlier necessity statement uses
these arguments as a hypothesis. C100 and C101 concern
different hypotheses on visible and missing parameters.
Neither limits the number of probes in the definition of
individual recovery. The two alternatives in the actual
decision problem, arbitrary closed probes and a fixed first
reading, remain separated as in C084. The exact level for
all closed probes and the converse in Q008 remain open.
No Lean changes or new computation enter these proofs.
