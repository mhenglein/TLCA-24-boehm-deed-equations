# Independent review of decidable comparison

13 December 2026 · A010 · [issue 33](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/33).
Two separate internal Codex readings. No external peer review.

## Ordinary reconstruction

The mathematics reader started with the original sheet and Coda, then
read the paper before the longer note, without opening Lean. The reader
reconstructed the closed-tuple reduction and the merge test, including
the strict example. For b a = b I the merge forces equality after a
further argument I. Taking a = J and b = I refutes the converse.

The reader requested direct hypotheses, an explicit test for moving an
argument out of binders, and a precise statement of the realization
lemma. In particular a stable abstract graph alone would not supply a
closed counterexample. The [revision](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/a3199a692067d868f363deab944b0f0dcc8b14ab)
states which part of Appendix H realizes arbitrary finite tables of the
required shape and separates it from the earlier choice of beta classes.
The reader rechecked Appendix J and accepted these repairs. The review
relies on the existing classifier and realization construction.

## Integration checks

The first partition draft misused list membership and supplied an extra
induction argument. A strict sublist proof now counts output distinctions.
The combined proof needed to stop applying the consistency lemma at
its first three arguments. The [proof](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/5ddcb4b57ac94dc98029e125fe9104196116a984)
contains both repairs and checked positive and negative examples.

The four evaluations in the [guide](../formal/README.md) produced true,
false, true and false. The two executable definitions report only propext
under the axiom query. The correctness theorems use propext, Quot.sound
and Classical.choice. Neither template numbering nor the merge criterion
calls a beta oracle. No small-time or small-space bound is claimed.

The [clean clone](../results/decision.json) at 3aaf2d5 passed 40 base tests,
488 exact axiom audits and fresh kernel replay. No experiments are registered.
The [standalone and paper checks](../results/decision-portable.json) cover the
same Lean files and the paper after the reader's changes. Pages 1, 4 and
15 were inspected as images. Rebuilding preserved the text and 100
distinct links including 91 pinned theorem targets.

## Formal reading

A separate source and Lean reader accepted the stated result. They checked
the definition of CleanBody and the marker condition against the sheet
and the Coda, the two directions of graph replay under binders, the
decreasing output-pair count, and closure under all satisfying assignments.
They checked that the sum of the four roots plus 3m+1 covers the parameters
and roots, and that model supplies distinct states for distinct colours.
They traced both Boolean equivalences through relation and the decoder
for all closed tuples. They inspected the two binder controls and the
strict example. They did not run a second build.

The reader stressed that total evaluation outside the stated domain has
no specification. A redex crossing the stripped prefix is allowed. The
decision theorem concerns the common positive arity fragment. It neither
exhausts the koan nor rests on the examples. These qualifications appear
in the paper, guide and claim statements. No logical objection remains.
