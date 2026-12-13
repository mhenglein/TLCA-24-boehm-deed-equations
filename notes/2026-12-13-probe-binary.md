# Characterizing a single probe at the identity

13 December 2026 · C037 · TLCA-24-binary · base af0eb4b.
[Issue 53](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/53).

## Proof outline

Use unrestricted beta conversion. A singleton that suffices has to give
the correct bit. A true equation can always be compared to itself and
the control y = y y fails at I. For a binary probe with readings A,B
the row I,y can generate every open term t in scope y. Translate each
application u v into a u' (a v'), with a fresh first slot a. Put a in
front of the result. This yields a clean neutral body reducing back to t
at I,y. To make the whole input eta-free, prefix one extra a when needed.

The equality at y = a (a y) makes B = A (A B). Replace an offending last
argument y by a (a y) in any body. This does not change either reading.
Thus full eta freedom and body-only eta freedom give the same sufficient
singletons here. The same construction works with extra tail variables.

Each t has an explicitly compiled reading E(t). To characterize S, check
whether E is a faithful map of beta classes preserving application, taking
I,y to A,B and respecting the action on the right of each allowed lambda
literal. Necessity uses the compiler. Sufficiency follows by induction
down a neutral tree, handling literal abstractions with that action.
Test the result against the exact singleton and the constant-table control.
Do not assume arbitrary beta classes can be represented at other candidates.

## First result

The prefix equivalence holds at I for every arity m ≥ 2. Write b for
the last slot. A sufficient bit cannot be complemented or constant.
The equation b = b is always true on both rows. Therefore no original
failure can test true. At least one such failure exists, namely b = b b,
so no original success can test false.

In particular b = a (a b) must hold at the probe readings. Both wrapped
sides are fully eta-free. In a clean body ending in an application to b,
replace just that final argument by a (a b). It is an application, so the
last prefix lambda cannot become an eta redex. The two rows are unchanged
up to beta. Every other body already gives a fully eta-free input.
Apply the assumed two-sided test to the modified bodies and transfer it
back. Restriction proves the other implication.

[Lean proof](../formal/FrontierResearch/ProbeBinary.lean) · First check
from the formal directory with the pinned toolchain and
`lake build FrontierResearch.ProbeBinary`. The argument uses no
normalization of either reading and applies only to singletons here.
