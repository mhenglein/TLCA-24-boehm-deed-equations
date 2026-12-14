# Independent reading of encoded comparison and the local implication

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [C068](../research/claims/C068.md) · [C069](../research/claims/C069.md)

An independent AI reader checked the Lean sources and the ordinary
arguments. These were internal reviews. Human review and priority
assessment remain open. The integrator ran the checks separately.

## First reading

The initial construction used b as head with n unused tail slots. The
reader confirmed both implications, including the arbitrary closed first
slot in the tag test, failure of a search leaving a rigid operator,
and the correspondence of actual marker readings with closed tuples.
They also checked the syntax realizers and the distinction between
β conversion at an abstraction and an unrestricted η rule.

The reader suggested counting η-redexes on the actual wrapped inputs,
recording reverse inclusion and classifying the one-quadruple implication.
The revision does all three. It also uses b y₁ … yₙ as the head so
every prefix variable occurs, with b alone still passed to the program.
When b is rigid the enlarged head stays rigid. When b is convertible to
a lambda both right sides already agree. Relying on the enlarged head
to expose a lambda in this second case would have been invalid.

## Second reading

The same reader rechecked [PointComparison.lean](../formal/FrontierResearch/Hierarchy/PointComparison.lean)
at SHA-256 `0892be8614ab857acf78206c7ff2ba1498559b5969932145528e18b38a70dbaf`
and the two claim drafts. They confirmed the two counts, inclusion,
the zero-tail case, transfer to raw D and η-free deeds, the successful
script argument and the ordinary specialization to I. We corrected the
wording about binders in C069. All **prefix** binders are used. X₀
has its own abstractions, all η-free. We also corrected three source
line links. The specialization to I changes the candidate in the local
test only. It gives no new decision result for single-probe sufficiency
at I.

The Lean reduction starts from a derivation of a primitive recursive
matrix. The Turing-machine interpretation, ordinary hierarchy labels
and consequences for changing the quantifier order are mathematical
arguments. The reader found no remaining substantive objection.
