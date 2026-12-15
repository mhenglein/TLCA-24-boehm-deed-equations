# Independent checks of the counterexample to Simple sufficiency

15 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [Q008](../research/questions/Q008.md) · [C204](../research/claims/C204.md)

**Verdict.** The independent readers found no remaining substantive
objection to the negative answer. These were internal AI reviews.
A fresh mathematical reader used the ordinary argument without Lean.
A separate formal reader checked the code and its dependencies.
Neither edited files nor ran builds. The branch owner's
[verification](../notes/2026-12-15-simple-general.md) is separate.
There has been no external peer review.

## Early objections

Two initial readings challenged the construction before the proof
of Simple was complete. A preliminary sketch used an extra disjunct
and a closedness check on a different field. One reader also
challenged the stronger interpretation that the guard forces A=X.
That interpretation fails and the argument keeps the exception. The [written proof](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/4a37f882141095dfe5547f1191d523221148c25d/research/claims/C204.md)
and formalization use precisely the three alternatives of
[Allows](../formal/FrontierResearch/SimpleGeneral/Reader.lean#L22).

- **An eraser passes.** A = λq k p t.I need not equal X. The
  [guard lemma](../formal/FrontierResearch/SimpleGeneral/Pin.lean#L219)
  gives a disjunction. Its second alternative already forces the
  two comparisons needed for closed rows. Likewise k=λx d.I
  passes the auxiliary test with no occurrences of d.
- **Passive terms may contain lambda arguments.** The special
  neutral-argument rule concerns the fresh u. An input such as p I
  becomes (u I) I on the first side. [Parsing](../formal/FrontierResearch/SimpleGeneral/Parse.lean#L130)
  accepts the full passive grammar, including partial and nested calls.
- **Closedness is semantic.** [Support](../formal/FrontierResearch/SimpleGeneral/Support.lean#L43)
  derives the required scope from equality after closing the free names
  with Ω. It does not assume a syntactically closed input.
- **The display compared with p can grow.** [The induction](../formal/FrontierResearch/SimpleGeneral/Transfer.lean#L81)
  descends on the left derivation only. The right derivation in
  [Carries](../formal/FrontierResearch/SimpleGeneral/Transfer.lean#L14)
  is universally quantified. No rank comparison between the two sides
  is needed.

## Independent mathematical reconstruction

The fresh reader reconstructed the λa b example and the extension
with common head b y₁ … yₙ in [aebbd6c](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/aebbd6c09536cfff3f275569f7195119e855a922). For a lambda
reading B the equations agree side by side. For a rigid B the
application remains rigid and cancels even when B diverges.
With b still free the same cancellation yields the opposite original
bits. The four counts are per body, in order 0,0,1,1.

The reader asked for an explicit account of the internal tags, bare x,
and the step from closed rows to normalized codes. In particular it is
incorrect to count raw occurrences of the tags inside the fixed program M.
Both tags occur there. The revised argument compares the variable
argument to a plain normal tree in a trial. A bare x can occur, for
example in λy.x, but its trial exposes a node under a lambda and cannot
imitate a plain lambda body.

The reader rechecked the changes in [84fbeea](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/84fbeea2e2c3e197fb8e2d15e6e5de288145d54c) and
accepted the closed-row argument, all-arity extension, syntactic counts,
tag distinction, trial proof and head-form control. The remaining
editorial suggestion was to specify the grammar. C204 now explicitly
excludes both node forms from plain trees and distinguishes a bare Ω
from an Ω inside an indivisible tag. The auxiliary description of G as
a syntactic biconditional is an ordinary lemma. Lean proves the two
consequences needed for the main theorem directly.

## Independent formal reading

The formal reader checked the proof at [f5ad443](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/f5ad443b25c0b8fb798bdae208941523e8a7462a)
and the strengthened inputs at [aebbd6c](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/aebbd6c09536cfff3f275569f7195119e855a922).
The [answer](../formal/FrontierResearch/SimpleGeneral/Answer.lean#L29)
chooses one closed x before the arity and all four bodies before
the markers. The probe quantifier uses both directions on raw and
normalized codes. The [syntax check](../formal/FrontierResearch/SimpleGeneral/Shape.lean)
uses `Full` for the input condition and every prefix slot. The two
`SingleExpansion` premises count syntax. No η-rule is added to β.

The reader checked the new reader and guard, the distinction between
closed and free readings, and the [full context rule](../formal/FrontierResearch/Hierarchy/PointCriterion.lean#L19).
Applying a display to fresh names uses [openTwo](../formal/FrontierResearch/SimpleGeneral/Displays.lean#L211).
[Literal reflection](../formal/FrontierResearch/SimpleGeneral/Literal.lean#L26)
and [replay](../formal/FrontierResearch/SimpleGeneral/Replay.lean#L131)
protect this step under substitution and additional binders.
There was no substantive objection.

The reader flagged the unrestricted candidate domain. In a separate
read of the added [head-form controls](../formal/FrontierResearch/SimpleGeneral/Answer.lean#L81)
at [84fbeea](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/84fbeea2e2c3e197fb8e2d15e6e5de288145d54c), the reader verified the finite reset,
scope preservation in reduction, stationarity of normal forms and
the deed corollary. Simple excludes every closed β-normalizing
candidate. This does not exclude η-free deeds as probes.

## Dependencies and limits

[C080](../research/claims/C080.md) remains necessary.
[C085](../research/claims/C085.md) gives the equivalent Splits rule,
so the converse fails there too. C204 uses neither the ordinary profile
theorem C095 nor unpublished experiments. The earlier four-site proof,
the conditional results for special laws, and the complexity bounds
remain valid. Older links now point to the answer in Q008.
The [exact level of individual recovery](../research/claims/C067.md)
and the possibility of a counterexample with only one η-redex in total
at a Simple X remain open here.
