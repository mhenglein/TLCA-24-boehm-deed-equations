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

## Application and abstraction arguments

Write R for the original row I,y₁,…,yₙ and D for the probe readings.
For any term t in the n tail variables take its representative a t'
from the outline. This is a variable-headed clean beta normal body.
Guarding the two children of an application prevents a beta redex
and leaves an application as final argument. This also works beneath
abstractions. At R it gives t up to beta. Define E(t) as its value at D.
The prefix argument above lets us use these body representatives
even if a representative itself ends in an eta-redex upon wrapping.

Suppose a singleton suffices. Apply the exact test to representatives
of t and u. It gives E(t) =β E(u) exactly when t =β u. Moreover if a
clean body p has value t at R up to beta, its value at D must be E(t).
Use this first on a single slot, then on two representatives applied
to each other. This gives the slot and application laws. Finally take a
representative as operator and a clean abstraction L as its argument.
This gives E(t L[R]) =β E(t) L[D]. There is no need to read a bare
lambda as an entire input body.

Conversely induct on p to get E(p[R]) =β p[D]. A variable uses the slot
law. In a neutral application the left child is neutral. If the argument
is also neutral, use the application law and both induction hypotheses.
If the argument is an abstraction, use the right-action law and the
induction hypothesis on the operator alone. Faithfulness now gives the
test in both directions. The same induction forces any beta-preserving
map respecting these laws to agree with E on every term. Indeed, evaluate
the representative of that term.

This criterion ranges over the full algebra of terms on the remaining
variables. Those terms may diverge. It does not promise a finite check.
The exact [singleton](../formal/FrontierResearch/Singleton.lean#L20)
satisfies it. The [constant probe](../formal/FrontierResearch/Control.lean#L28)
fails it even though all three earlier necessary conditions hold.
