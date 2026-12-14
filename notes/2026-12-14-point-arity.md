# Arity and substitution in the individual problem

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `55d0c60124a8641166476d31d9b9cd905d02ae67`

## Question and route

C050 removes the marker choice at fixed arity. Does changing the
number of free tail slots change which closed X work? The following
argument was suggested by an independent investigation of finite
patterns. It would reduce the global problem to two arguments. It
does not remove the quantification over all input pairs.

1. A simultaneous substitution by neutral normal terms preserves the
   exact input promise. Every closed target row pulls back to a closed
   source row. Therefore comparison of actual encoded sets pulls back
   to comparison after translation by the tuple theorem.
2. Require a section on residuals. Each transformed residual should be
   a substitution into an original one. A further substitution must
   restore the original up to β. This reflects all comparisons at X.
   The two transfers should permit a change of candidate as well.
3. To move from arity m+1 to k+2 map the first name a to the new
   first name and each tail i to b πᵢ, with b the last new name and
   πᵢ a closed normal projection for m slots. Use the finite table on
   free variables to undo this at the original residual. This works
   also for m=0. In the converse direction above one, interchange the
   two arities.
4. Test a stronger consequence. Substitute a neutral normal first
   expression P with P[X] equal to a given closed Y. Let the compiled
   tail be independent of every name in P. A point at X should imply
   a point at Y. Combine with the existing obstruction at the identity
   and generalize to operations with any fixed number of free names.
   Check all quantifiers and whether a single exact row can likewise
   be transferred.

A proof must keep common arities on both sides of each equation and
use only β, allowing any number of internal η-redexes.

## Result

[C072](../research/claims/C072.md) proves the transfer, including
existence of a single exact probe. The extra fresh slot suggested
in step 4 is unnecessary. The first expression may already use the
tail name b employed for the projections because its open residual
is β-equal to a closed term. No such conclusion follows from merely
obtaining Y after specializing b. [Review](../reviews/point-guard.md).
The next question is whether the freedom to replace the first entry
in C071 is enough for every individual point to admit an exact row.
