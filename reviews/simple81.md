# Independent checks of the four-site test

15 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A031](../research/approaches/A031.md)

These were internal AI reviews. The readers had read-only access.
They did not run builds. Checks from the branch owner are separate.
There has been no external peer review.

## Lower orders

The first reader reconstructed the two tests from the handoff
bodies and the ordinary arguments of [C198](../research/claims/C198.md)
and [C199](../research/claims/C199.md). In particular the shift
keeps the first argument of u and the unordered triples count
multiplicity. The left and right order-one orbits have disjoint
middle fields. The reader recovered 72 and 65 exclusions with
the three survivors besides 0001. We made the exact-order
assumption explicit, added the calculation of the two orientations,
and corrected the direct reference for realizing a row to
[Reading.realize](../formal/FrontierResearch/Reading.lean#L24).

The same reader checked the Lean statements at
[db8e2a5](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/db8e2a58908be8f4c8e3dc70c0c7b802dbc1a420).
The two directions in [Vector.excluded](../formal/FrontierResearch/Simple81/Table.lean#L65)
use actual η-free deeds. The reader flagged that the raw test
needs a bridge to normalized codes and that high-order agreement
is stated for rows. [Vector.normalizedIff](../formal/FrontierResearch/Simple81/Boundary.lean#L10)
now gives that bridge. We retain the row hypothesis for
[highAgree](../formal/FrontierResearch/Simple81/Lower.lean).
[Mask.order](../formal/FrontierResearch/Simple81/Mask.lean#L16)
uses a rigid body, so the order-one witness has exact order one.

## Same candidate

The first reading of [C200](../research/claims/C200.md) treated
reflection as provisional. The reader questioned arbitrary
environments, possible collisions of the projection terms with
the grammar, the left path through the fixed terms, reductions
under binders, and the use of arbitrary data in a box.
The revised proof distinguishes syntactic preservation from
reflection on environments with object readings. It spells out
all four sorts, renaming and substitution, the crossing cases
and cancellation of the two sets of local binders. Only Ω needs
a reading as the chosen data head. The expansion calculation has
an explicit hypothesis that the translated head is β-equal to
a box. There is no privileged syntax for fixed λ-terms.

Two readers then checked the formal definitions and proof on
the route to [26311fd](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/26311fda5b907dc1248b7b38c58122bffd853d80).
Both found support for the same-candidate result, including
divergent X. The first checked the de Bruijn offsets in
[Bodies](../formal/FrontierResearch/Simple81/Bodies.lean),
the preservation of internal η-redexes, quantifier order,
and the treatment of Ω and of reductions inside the half-open
dispatcher. We corrected the prose for the first D, whose
left path ends at k. The second reader checked the raw code
against the normalized version and the possible preimages
under the profile b↦2. We linked both code conventions and
expanded the inverse calculation using the two arity counts.
This final corollary depends on the ordinary C095. The image
does not distinguish the three preimages at a data site.

Two clarifications from the writer follow from the proof files.
The dependency on [codeIff](../formal/FrontierResearch/Simple81/Meaning.lean)
is real. The chain is oneDeed, rowIff, lawsIff, codeIff and
Read.reflect. And the statement with all closed probes in
sameCandidate can indeed be restricted to η-free deeds by
oneDeed. The latter chooses its witness before the four depths.

## The remaining three comparisons

A separate pass checked [C201](../research/claims/C201.md)
against the unchanged open equations. The reader found no
crossing redex missing from the marked lifting. We expanded
the base case because the reduct without bare x and the
reduct without bare y can differ. The reader agreed that
unbounded growth alone cannot settle set equality. A suggestion
that only infinite leading order could remain was too strong.
The last example of C201 shows why growth by itself imposes
no such condition. No unrestricted equality is inferred.

The formal review at [5f01802](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/5f018027a2a077b86437b70a87a07acf17aa7333)
checked the direct and packet positions, the applied expansion
case, the use of maximal application lengths below binders and
the step from a closed probe to its two readings. The proof uses
a weaker invariant for closed constants than the prose, as now
explained in C201. It uses parallel reduction. Ordinary steps
are included by leaving the other subterms idle, and each
parallel step is a finite sequence of ordinary steps by induction
on its derivation. The reader confirmed the restriction concerns
a full β-normal form. The count of occurrences remains ordinary.

## Divergent separator

The first reader reconstructed C202 from its outline and then
checked the six Lean modules leading to
[8f66bcb](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/8f66bcb93ed5a07c125695261da33ea48289daf8).
The reader verified that all reducts of D D have a rigid left
spine, that a common finite iterate gives matching nonempty
history prefixes, and that the rotation and exchange tests handle
repeated values. The forced offset is one. The proof gives
three deeds at each fixed arity and marker family and covers
arbitrary natural depths. It does not assert minimality or
distinctness of the three deeds. The reader emphasized that
the result in [Vector.forward](../formal/FrontierResearch/Simple81/Direct.lean#L78)
concerns one orientation.

Separately the second reader verified why changing only the
closed tail could not reverse that test for a right digit 1.
Even when the live triples line up later, their earliest
unequal cells remain [u E,B,u B E] and [E,u B E,u E].
That check concerns C202 only. It motivated checking the
replacement of the recorded cells in C203 separately.

## The reverse witnesses

The first reader reconstructed [C203](../research/claims/C203.md)
from the outline and then read the new Lean proofs through
[Exact](../formal/FrontierResearch/Simple81/Exact.lean).
The generalized [Recorder](../formal/FrontierResearch/Simple81/Machine.lean#L9)
assumes substitution, β-congruence and invariance under rotation
and reversal. Both recording functions satisfy all four. The
three-class merger recovers the **datum** outside its special
classes. It does not require injectivity in every parameter.
The reader checked the distinct test at right digit 1, the
closed tail at the left digit, finite history alignment and the
transfer to normalized codes via an η-free deed in each direction.

The reader also flagged the use of classical reasoning in
[guard](../formal/FrontierResearch/Simple81/Replace.lean#L61).
[The inventory](../formal/audit.json) lists Classical.choice,
Quot.sound and propext there and at Vector.comparison. The
claim is for arbitrary natural depths in the four-site family.
The count 80 refers only to competitors of 0001 in the finite
table. The reader found no remaining objection at this scope.
