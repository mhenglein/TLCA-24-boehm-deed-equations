# Verification evidence

## Adaptive search, certificates and complexity

[Receipt](adaptive.json) · [First readings](../reviews/certificates.md) ·
[Article and formal review](../reviews/adaptive.md) ·
[Reproduction](../docs/reproduction.md) ·
[Integration SHA and hosted checks](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/83)

The [two-test proof](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/bf7da6f405739a0a165198eb1f9818e2ce7fcb4e),
[adaptive obstruction](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/26dcb500a81bca56f584c795ecbbe5bc65891707) and
[totality reduction](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/d2d043b9acf1d8c1421627d3cfc36b4f15e7592d)
are combined at [fc9b371](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/fc9b371feba3b0d355c96eac09f3ac9300aeae6f).
A clean clone passed the 45 tests and both registered fixture suites.
E001 has 91 positive and 165 negative cases. E002 has 116 joins,
37 distinct normal forms and one expected unknown. These bounded
checks do not prove any impossibility or completeness claim.

The modular audit covers 1,383 declarations across 137 modules including
the aggregate. The previous 1,225 exact dependency sets are unchanged.
Of the 158 additions, 14 need no axioms, seven need only `propext`,
86 also use `Quot.sound` and 51 use those two with `Classical.choice`.
The [inventory](../formal/audit.json) contains no project axioms. The
clean modular replay and separate 17,476-line standalone replay passed
on Lean 4.33.1. The first combined single-file run failed when two
unqualified calls to `single` resolved to another declaration. Explicit
`HeadEval.single` fixed it. Only the corrected revision counts as a pass.

The [publication checkout](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/a86ee88d49407f08d824f90b72beeba53b145aa6)
rebuilt all three articles from the source ZIP. Text, links and rendered
pages matched, all fonts were embedded and all 66 pages were inspected.
The main manuscript has 54 pages. Its 305 targets include all 268 older
links and 287 Lean declaration links. Across the package the eight
proof revisions account for 137 versioned Lean files, checked against
GitHub objects. All 19 distinct web targets outside GitHub file links
returned HTTP 200. The two historical PDFs are byte-for-byte unchanged.
[External review](../docs/external-review.md) remains a separate step.

## Existence, reuse and recognition

[Receipt](observations.json) · [Readings](../reviews/observations.md) ·
[Integrated revision and hosted checks](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/77) ·
[Reproduction commands](../docs/reproduction.md)

The checked proof checkpoints are [c7afce7](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/c7afce7a369e0c691447b2f8a65ae3ba69d68bd3) for finite observations,
[390e272](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/390e272d11efa4e164284f156785112855956468) for reuse, [b3f2a25](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/b3f2a25ed37e6bc7b54f14b27ef8d9d4b687b89e) for semidecision and
[5c1a8c3](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/5c1a8c373c13e5f6b131061cc10f1ed83555a856) for the [short Lean guide](../formal/FrontierResearch/Observations.lean).
The last revision passed the clean modular check and a separate
standalone replay of 15,140 lines with Lean 4.33.1. The tooling ran
45 tests. Both fixture suites passed. E001 has 91 positive and
165 negative cases. E002 has 116 joins, 37 distinct normal forms
and one expected unknown. These fixtures do not prove a general result.

The [then-current inventory](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/5c1a8c373c13e5f6b131061cc10f1ed83555a856/formal/audit.json) covers 1,225 declarations
in 111 modules including the aggregate. All 1,132 previous axiom
sets are unchanged. Of 93 additions, three need no axioms, three
use only `propext`, 34 also use `Quot.sound` and 53 use those two
with `Classical.choice`. There are no project axioms. The receipt lists
each new dependency set and the source hashes.

A clean checkout of [5a673dd](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/5a673dda0baa1373ce7150b063cea3af2346fdba) rebuilt all three PDFs from the
packaged LaTeX. Text, rendered pages and link sets matched. That
main paper has 47 pages and 268 distinct links, including all 239
previous targets. The 252 links to Lean declarations in 97 files
match the lines and names at five revisions. The file objects agree
with GitHub. The other 16 links responded to HTTP requests. Visual
inspection covered the full paper and the revised pages. The two
companion papers are unchanged.

The [adaptive question](../research/questions/Q007.md) concerns
termination only on genuine equations. The stronger stopping
requirement on all replies is ruled out. The machine simulation
and arithmetical hierarchy bounds are paper arguments.

## Information and decision boundaries

[Receipt](information-boundary.json) · [Proof](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/cba14310bb0332a2fd3d3170bd05ae5618bf9477) · [Publication](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/d95702937d500b32a7b1116251b3c9c409cb9a2c) ·
[Independent readings](../reviews/information-boundary.md) ·
[Integration and hosted checks](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/73) · [Reproduce](../docs/reproduction.md)

The four proof checkpoints are [6c38477](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/6c384779fddb3b709481189e995aaebec5d92c8c) for observations,
[a2dd0bc](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/a2dd0bcb723c88af30895ec50814b5e982436a1c) for individual candidates,
[fbaf6aa](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/fbaf6aafd88bed347a562dd198e080ea0cd71b3c) for the decision problems and
[cba1431](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/cba14310bb0332a2fd3d3170bd05ae5618bf9477) for the raw statements. A clean clone of the last
revision passed 45 tooling tests and both fixture suites. E002 includes
an expected UNKNOWN. Neither suite proves a general statement.

Lean 4.33.1 audited 1,132 declarations in 95 modules including the
aggregate. The 1,041 previous axiom sets are unchanged. Among the 91
new entries, three need no axioms, five use only `propext`, 42 also
use `Quot.sound` and the remaining 41 use those two and
`Classical.choice`. There are no project axioms. Fresh kernel replays
passed for the modular proof and the standalone file of 13,643 lines.
The receipt gives the exact dependencies for the additions
and the source hashes. The [full audit](../formal/audit.json)
covers all 1,132 declarations.

A clean check at [d957029](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/d95702937d500b32a7b1116251b3c9c409cb9a2c) rebuilt the three PDFs from
the packaged LaTeX. The 43-page article has 239 distinct targets
including 226 pinned Lean links. All 213 earlier targets remain.
The 81 linked proof files across four revisions matched their GitHub
tree entries. All 13 other targets responded, including the DOI
for Barendregt's paper on a full request after a range timeout.
Both companion PDFs and their own proof pins are unchanged.
The check compared page renders, text and links. Visual inspection
covered the complete set, including a new pass over revised pages.
The receipt records the exact source versions and tools. Later
ledger edits leave the verified proof and publication files unchanged.

## Deed probes at the identity

[Receipt](deed-probes.json) · [Main commit and proof checks](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/68) ·
[Publication and readback](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/69) ·
[Independent readings](../reviews/deed-probes.md) · [Reproduce](../docs/reproduction.md)

At [7002256](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/7002256eebedf77916dcdc6ef37d0d2828de2d23) the clean
source check passed both registered example suites, 44 tooling tests,
the Lean 4.33.1 build, exact audit and fresh kernel replay. The four
new modules add 24 entries. The 1,017 earlier axiom sets are unchanged.
Of the new entries, 12 use propositional extensionality and quotient
soundness and 12 also use classical choice. The inventory covers
1,041 declarations in 89 modules including the aggregate. The separate
12,474-line standalone file passed fresh kernel replay too.

At [a2ad192](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/a2ad1926b7095bbad909a40246752b2fd90794af) the clean
source ZIP rebuilt the 38, 5 and 7 pages of the three PDFs with
matching text, links and rendered pages. All 193 earlier main-paper
targets remain. The article now has 201 Lean links to declarations
in 75 files plus 12 other targets. The companions retain their
original bytes. All three were inspected visually. The new test
rejects a wrong or malformed deed citation. The linked issues record
the final ledger check and hosted runs separately.

## Two probes at the identity

[Receipt](finite-member.json) · [Proof and main commit](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/60) ·
[Manuscript and hosted checks](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/67) ·
[Internal review](../reviews/finite-member.md) · [How to repeat the checks](../docs/reproduction.md)

A clean checkout of [2e994c8](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/2e994c8e27c0b61f9a5f376222bdd8df05e78546)
passed both example suites, 43 tooling tests, the Lean 4.33.1 build,
the exact axiom audit and fresh kernel replay. All 968 earlier axiom
sets are unchanged. The seven new modules bring the total to 1,017
declarations in 85 modules including the aggregate. The only foundations
used are propositional extensionality, quotient soundness and classical
choice. The standalone file has 12,175 lines and passed fresh replay.
The receipt includes its SHA-256 digest and the full source tree ID.
The examples verify separate variants. The proof of [Q005](../research/questions/Q005.md)
uses unrestricted β-conversion and no search bound.

At [a4e9a5d](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/a4e9a5dcf5e4e729c76489217507f83a1b9048bd)
the new test for independent proof links brings the tooling count to 44.
The [final paper](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/52e527a7b0f576831e1a189d06a06f9a36d39adb)
gives Theorem 8 and the construction in Lemma 10 in
[Appendix S.2](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/52e527a7b0f576831e1a189d06a06f9a36d39adb/output/pdf/tlca24.pdf#page=31).
The 36-page paper retains all 176 earlier
targets and adds 17 Lean links. The 182 Lean targets now cite 71 modules.
Both companion papers are unchanged. The three packaged sources rebuilt
from a clean checkout. Text, links and rendered pages matched all
published PDFs. All fonts were embedded. All 48 pages were inspected.

## Two variants

[Joint receipt](variants.json) · [Public revision and hosted checks](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/66) ·
[Internal review](../reviews/variants.md) · [Run from a clean clone](../docs/reproduction.md)

At [ece531d](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/ece531d848452a7bb0500fd6c7ebb2fb0b5ab660)
a clean reproduction passed the 43 tooling tests, both registered
example suites, the modular build, exact axiom check and fresh kernel
replay. The 78 modules include the aggregate. All 877 earlier axiom
sets were preserved. The 29 fixed-parameter and 62 βη entries bring
the total to 968. There are no project axioms. The isolated 11,411-line
file also compiled with warnings as errors and passed fresh replay.
The receipt includes its SHA-256 digest, the source tree ID and hashes
for the relevant proof and verification files.

The approved question, three manuscripts, source package and PDFs match
the preceding edition. The check verified the 165, 23 and 32 distinct
Lean links in the respective manuscripts at their pinned revisions.

The [fixed-parameter](open-inputs/README.md) and [βη](beta-eta/README.md)
directories preserve the earlier, separate handoff checks. The combined
library includes both. [E001](../experiments/records/E001.md) and
[E002](../experiments/records/E002.md) exercise the examples independently
of Lean. Neither bounded check proves its corresponding theorem.

## Typeset manuscripts

[Edition hashes and checks](typesetting.json) · [Internal reading](../reviews/typesetting.md) · [Build instructions](../docs/reproduction.md#rebuild-the-paper) · [Public commit and hosted checks](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/63)

The [source package](../output/latex/tlca24-source.zip) includes the current
paper and both historical companions. The receipts below describe earlier editions. Their page counts
and PDF hashes apply to the linked commits.

A fresh clone of [140cb93](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/140cb937ee61981cc81872acf0dc697a07841fc8)
passed all 43 tooling tests and the full paper check. The ZIP built
without typesetting warnings. Text, URL sets and rendered pages matched
the committed PDFs. Each original link target remains available in the
corresponding article. All fonts are embedded. The editor inspected
every page and rechecked the changed pages after corrections.

| Manuscript | Pages | Distinct Lean targets | Other targets |
| --- | ---: | ---: | ---: |
| [Sharp recovery and loss](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/140cb937ee61981cc81872acf0dc697a07841fc8/output/pdf/tlca24.pdf) | 33 | 165 | 11 |
| [Closed tests](../output/pdf/deeds.pdf) | 5 | 23 | 7 |
| [Whole solution sets](../output/pdf/whole-relation.pdf) | 7 | 32 | 3 |

At that edition the formal sources, audit files, proof checker and approved
problem were unchanged from [5f3685c](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/5f3685caf0eafdeeb69acc7a7ad3b2d7fcbc46e7).
This check verified the cited declarations at the three proof revisions.
It did not run a new Lean build or any experiments. See the recorded
kernel replays below.

## A013 · Exact probe criteria

[Clean checkout receipt](character.json) · [Standalone and paper receipt](character-portable.json) · [Internal readings](../reviews/character.md) · [Public revision and hosted checks](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/52)

The [proof pin](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/01489fcff28e0498504b249b218a08f0d5cc3cc8) passed 41 tooling
tests and the modular check in a clean source checkout with the installed
Lean 4.33.1 toolchain and Python 3.12.5. The proof and its verification scripts
match that receipt. The later typesetting work updated the paper checks. The empty experiment suite reports NOT_RUN. Read the
separate formal, infrastructure and gate results, all PASS.

| Check | Outcome |
| --- | --- |
| Modular proof | 877 audited declarations across 72 modules including the aggregate. Fresh kernel replay passed. |
| Exact axiom sets | 111 empty, 54 propext only, 2 Classical.choice only, 432 propext and Quot.sound, 278 all three |
| Standalone proof | 10,028 lines. The independent single-file build and fresh kernel replay passed. |
| [Paper checkout](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/2b543bf9c977efa649db36cf5b5dff0a312918f2) | 31 pages, 165 distinct theorem targets across 64 modules and 11 other links |

The portable receipt gives the standalone SHA-256, paper revision and PDF
SHA-256. The paper changed after the proof replay. A clean rebuild with
Tectonic 0.17.0 and Poppler 26.06.0 matched the extracted text and links.
We checked all rendered pages and the changed pages again after revision.
The two replays use the same Lean kernel. These checks leave the fit to
the informal question and to prior work for readers to assess.

## A012 · Earlier human review copy

[Clean checkout receipt](polish.json) · [Standalone and paper receipt](polish-portable.json) · [Independent readings](../reviews/publication.md) · [Publication record](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/50)

The [clean checkout](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/9f0d95d036f2e48b61a2a16e9ac35e5884770ec7) passed 41 tooling tests and the
modular proof check with Lean 4.33.1. All formal, script and test sources
match the receipt. The separate standalone file builds with warnings
as errors and no package imports. Both kernel replays passed.

| Check | Outcome |
| --- | --- |
| Source-located Lean declarations | 821 across 66 modules including the aggregate |
| Exact axiom sets | 107 empty, 53 propext only, 2 Classical.choice only, 420 propext and Quot.sound, 239 all three |
| Standalone source | 9,284 lines with SHA-256 in the portable receipt |
| Paper at A012 | 23 pages, 134 Lean targets in 58 modules and 9 other links |
| Earlier papers | 4 and 6 pages, 23 and 32 Lean targets at their respective revisions |

The [final paper checkout](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/42839155b473a9f7b486876915cb79b4b942de9e)
changed only the README, LaTeX and PDF after the clean proof check.
A clean rebuild matched the full text and all link targets. The changed
first three pages were inspected again. Pages 4–23 rendered identically
to the preceding inspected draft at 480 pixels on the longer side.
All nine external targets returned HTTP 200, including the cited PDF pages.
The older papers also matched their sources. These comparisons ignore
PDF metadata. The receipt records the hash of the actual published bytes.

No experiment was registered. The experiment field is NOT_RUN and the
combined status is INFRASTRUCTURE_ONLY. The separate formal, infrastructure
and gate fields all passed.

## A011 · One closed translator

[Clean checkout](probes.json) · [Standalone and paper checks](probes-portable.json) · [Review record](../reviews/probes.md) · [Issue 34](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/34)

The [frozen checkout](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/db8a3fe5a7d3166539d1186009c8fed2bd1820c3)
includes the proof at fb037a3. It passed 40 infrastructure tests, the
819-declaration audit across 65 modules, and both fresh kernel replays.
The standalone file has 9,245 lines. After review, the [updated paper](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/d53bb46dd6023d25b19f5d64f2cd96f093aa4619)
passed a clean rebuild matching all 23 pages of text and 138 distinct
links, including 129 Lean declarations. The experiment registry was
empty, so the aggregate status is INFRASTRUCTURE_ONLY. The independent
formal field is PASS.

## A010 · Deciding inclusion and equality

[Clean checkout](decision.json) · [Additional checks](decision-portable.json) · [Issue 33](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/33)

The proof at 5ddcb4b passed the audit and both kernel replays. The clean
clone at 3aaf2d5 includes its 43 modules and 488 audited declarations.
The [paper](../output/pdf/tlca24.pdf) at a3199a6 adds the requested
realization lemma. The paper check compared all 100 distinct links and
the text after rebuilding. See the [review](../reviews/decision.md).

## A009 · Sharp boundary, arities and decoding

[Clean checkout](sharp-boundary.json) · [Additional checks](sharp-portable.json) · [Issue 29](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/29)

The [combined revision](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/7d1a2294dc96d3a6f9cba53bedd99a8a16160ab2)
was checked from a clean Git clone by the reproduction script. The 40
infrastructure tests, 432 exact declaration audits, fresh modular and
standalone kernel replays, and all 91 distinct rendered paper links passed.
The receipt's overall INFRASTRUCTURE_ONLY label reflects an empty experiment
registry. Its formal field is PASS. No computational search is used to infer
completeness. The receipt includes the modular proof, audit, test and script hashes.
The [revised draft](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/35bcb8a3b29213c1ab3a4e8427aad736034f929c)
links to the matching proof at 6dff66a. Its final two wording changes were
checked by re-rendering pages 1 and 14 and rebuilding all links.

## Version 1.1.0 · Eta-free recovery

[Modular receipt](eta-free.json) · [Standalone and paper checks](eta-portable.json) · [Independent readings](../reviews/eta-free.md) · [Release log](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/24)

The [proof revision](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/c324982a6374c3d7a452564c0117bb84e23b93ec) was cloned from GitHub. The reproduction script made another clean checkout. Each proof file, the audit, scripts, tests and workflows matched the hashes in the receipt. The [paper revision](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/4970bf2514214ba12aef4bd215b1fc20f716cb68) uses the same proof and pins its declaration links there. The PDF was rebuilt in the clean checkout and compared by text and targets. All 13 pages were also rendered and inspected.

| Check | Result |
| --- | --- |
| Generated index, paths, links and 40 tooling tests with Python 3.12.5 | PASS |
| Lean 4.33.1, 32 modules including the aggregate, exact axiom sets, fresh replay | PASS |
| Standalone file of 4,454 lines, warnings as errors, fresh replay | PASS |
| 75 distinct Lean links and eight external links in the PDF | PASS |
| Experiments | NOT_RUN, empty suite |

The [audit](../formal/audit.json) includes 361 named theorems and 18 proof-valued projections. All 271 earlier entries match. Of the 379 entries, 50 use no axioms, 19 use only propext, one uses only Classical.choice, 202 use propext and Quot.sound, and 107 use all three. No project axioms or proof placeholders are allowed. Both replays use Lean's kernel. The receipt records PASS for formal, infrastructure and gate. INFRASTRUCTURE_ONLY refers to the empty experiment suite. See [reproduction](../docs/reproduction.md).

## Release 1.0.0 (historical)

[Clean receipt](release.json) and [standalone and paper record](portable.json) for [eb59f18](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/eb59f180bd8224559ab68eaa05a68e551405194e), 13 December 2026. The check began with a fresh GitHub clone. The reproduction script made a second clean checkout without hard links and hashed every tracked file. The [post-review paper](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/c05415d056d62d3027436098929d829e731d0c84) changed the TeX and PDF only. Its rebuild and final hashes are in the post_review_paper field. The [release log](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/20) records the final revision and hosted runs. The paper pins [10705fe](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/10705fe292ecfd203896c37391405224468970a5), which has identical Lean sources and proof inventory.

| Check | Result |
| --- | --- |
| Index, links and 40 tooling tests on Python 3.12.5 | PASS |
| Lean 4.33.1 build, exact axiom sets and fresh kernel replay | PASS |
| Generated 3,137-line Lean file, warnings as errors, fresh kernel replay | PASS |
| Nine pages rebuilt and compared, 53 distinct theorem links checked | PASS |
| Eight other links in the PDF, HTTP readback after redirects | PASS |
| Experiment suite | NOT_RUN, zero entries |

The proof audit includes 262 explicit theorems and nine proof-valued structure projections. Of those 271 declarations, 41 have no axioms, 16 use only propext, 164 use propext and Quot.sound, and 50 also use Classical.choice. See [the v1.0.0 inventory](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/v1.0.0/formal/audit.json) for the exact set per declaration. No project axioms, proof placeholders or native evaluation are used. This is kernel replay with the same Lean implementation.

The summary label INFRASTRUCTURE_ONLY comes from the empty experiment suite. In the modular receipt, formal, infrastructure and gate each report PASS. The [reproduction protocol](../docs/reproduction.md) lists commands and limits. The two receipts below are retained for the earlier versions only.

## Entire closed solution sets, historical check

[Clean source receipt](whole-relation.json) at [a54a69e](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/a54a69e6c98a06e9f63e63c650e50d146048124f), 13 December 2026. Python 3.12.5, macOS arm64 and the existing Lean 4.33.1 installation. The runner used a fresh local clone with no hard links. After checkout it hashed the tracked inputs and left the tracked tree clean. This is the receipt for C005-C007 at that revision.

| Check | Outcome |
| --- | --- |
| Repository checks and 35 tests | PASS |
| Lean build with no external Lean packages | PASS |
| Exact axiom sets, all 203 theorems | PASS |
| Fresh kernel replay of FrontierResearch and its dependencies | PASS |
| Experiment manifest | NOT_RUN, zero entries |

The [inventory at that revision](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/a54a69e6c98a06e9f63e63c650e50d146048124f/formal/audit.json) had 30 declarations with no axioms, 15 with just propext, 125 with propext and Quot.sound, and 33 with those two plus Classical.choice. The main two theorems Rows.classification and Rows.counterexample are in the last group. The original 111 axiom sets are unchanged. The additional 92 include the guard, enumeration, recursion and reduction invariants. No project axioms, proof placeholders or native evaluation are used.

The empty experiment manifest yields the aggregate label INFRASTRUCTURE_ONLY. The separate formal, infrastructure and gate fields all read PASS. The receipt covers the source checkout at that commit. Installation, external peer review and priority are outside its scope. See the [verification protocol](../docs/reproduction.md).

## First paper, historical check

[Clean source receipt](verification.json) for [9a76852](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/9a76852eed8408c0a00d98b050c9a38419f3feab), 13 December 2026. The runner cloned the committed checkout without local hard links, hashed the tracked files and checked that the tree stayed clean. The proof at that receipt was identical to cde8b27. The new audit above supersedes this inventory for the combined project. See [review](../reviews/README.md).

| Check | Outcome |
| --- | --- |
| Registry, generated index, links and 35 unit tests | PASS |
| Lean 4.33.1 build and exact inventory | PASS, 111 theorem declarations |
| Fresh kernel replay of the aggregate and its imports | PASS |
| Experiments | NOT_RUN, empty manifest |

The receipt labels the experiment-free suite INFRASTRUCTURE_ONLY. Read the separate formal and gate fields. Python 3.12.5 and existing Lean binaries were used. No downloaded Lean project dependencies.

The [historical inventory](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/9a76852eed8408c0a00d98b050c9a38419f3feab/formal/audit.json) allowed no axioms for 15 declarations, just propext for 11, propext and Quot.sound for 63, and those two plus Classical.choice for 22. No theorem uses sorryAx or a project axiom. A replay uses Lean's kernel and cannot detect an incorrect mathematical specification.

[Reproduction commands](../docs/reproduction.md) · [Formal guide](../formal/README.md)
