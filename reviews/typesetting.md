# Reading the typeset articles

13 December 2026 · [Editorial scope](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/63) · [Independent reading](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/65) · [Original editions](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/5f3685caf0eafdeeb69acc7a7ad3b2d7fcbc46e7/paper)

This review covers changes in presentation. A separate AI reader worked
without editing the articles. Earlier [mathematical and formal reviews](README.md)
cover the proofs. Human peer review and assessment of priority remain open.

## Main article

The reader passed [the revised manuscript](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/6d8ece20662212cc40f9fc6915a79ec1847c51a5/output/pdf/tlca24.pdf).
The reading found no change to the mathematics or Lean coverage.
Numbering, proof navigation and readability passed. The reader asked
about the byline and the earlier revision in the formal links.

- We kept the byline empty. Software citation metadata does not establish
  authorship of a paper. The disclosure appears once in Appendix T.
- The [linked revision](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/01489fcff28e0498504b249b218a08f0d5cc3cc8)
  identifies the audited proof. The cited Lean modules are byte-identical
  to those in the new edition. A fixed revision keeps line links stable.

The editor compared the source equations, labels, bibliography and Lean
targets with the previous edition. During conversion, a cross-reference
mistakenly replaced the literal argument in `f(1)`. Restoring the argument
and checking the other equation references resolved this before review.
The original quantifiers on the markers, candidate and equation remain
in Section 1. Sections 2 and 3 keep the literature arguments separate
from the direct constructions checked in Lean. Appendix T groups the
declarations and states which verification commands to run.

## Historical companions

The [integrated drafts](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/5e526200a03def8c196353505b3375c45b809a96/paper)
replaced the preliminary PDFs. The [edition checked from a clean clone](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/140cb937ee61981cc81872acf0dc697a07841fc8/paper)
puts the quantifiers of the second companion in the same order as its
Lean witness, clarifies the two truth values and matches the table in
the main article.

- In [What can a deed equation tell us?](../output/pdf/deeds.pdf),
  idle parallel rounds count. One bound must work for every closed
  substitution. The certificate uses the height of the displayed
  unreduced syntax. Appendix A explains the extra application in
  [the historical formal test](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/cde8b2776b641c4f3be86b4c99d736b962d37470/formal/FrontierResearch.lean#L39).
  Contracting it preserves conversion. We make no claim that it preserves
  the numerical bound. The decoder premise and the use of Plotkin's
  result remain explicit.
- In [What all closed solutions can miss](../output/pdf/whole-relation.pdf),
  Section 2 uses the witness lemma to prove the higher-arity case of
  the theorem. The first typeset draft mislabeled this step as a proof
  of the lemma itself. Sections 3 and 4 supply the lemma. For each
  arity above one a single triple works for every marker list, as in
  [the original construction](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/a54a69e6c98a06e9f63e63c650e50d146048124f/formal/FrontierResearch/Rows.lean#L193).
  The two constant probes still show that the common encoded set is
  nonempty and proper.

The independent reader accepted both companions, including the final
quantifier order and the table in Appendix B.2. The reader found no
lost result or change of scope and suggested spelling out the historical
marker convention. A closed βη-normal marker is a closed term satisfying
both `Normal` (no β-redex) and `EtaFree` (no η-redex). The marker list
also requires pairwise distinctness. See the two definitions of
[Markers at cde8b27](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/cde8b2776b641c4f3be86b4c99d736b962d37470/formal/FrontierResearch/Normal.lean#L21-L25)
and [Markers at a54a69e](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/a54a69e6c98a06e9f63e63c650e50d146048124f/formal/FrontierResearch/Normal.lean#L21-L25).
The current article also allows the explicit decoder alternative
under the conditions in Section 1. No substantive objection remains
from this internal reading.

## Production checks

The editor inspected the 33, 5 and 7 pages of the three articles,
respectively. The PDF comparison retained every distinct URL and every
linked theorem name, module and line. The [edition receipt](../results/typesetting.json)
records the clean build, page comparison and file hashes. See the
[verification guide](../docs/reproduction.md#rebuild-the-paper) for
the commands. The checks establish agreement with the supplied proof
revisions. They leave the interpretation of the original question and
external evaluation of the results to readers.
