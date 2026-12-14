# Review of transfer at projected tuple laws

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `b8c2d209c6b1638caed1fa5b6ec8b9f6ba1d0822`

[Plan, failed induction and repair](../notes/2026-12-14-point-endpoints.md)

## Ordinary proof review

Independent AI readings and writer's dependency check.
External human review remains outstanding. No new Lean
declarations or axioms in this group.

* C166. Cancellation at the reader uses literal Church
  tuples. A projection can diverge on a nonendpoint.
  Only at a crossing does the value at an outside
  binder give independence from that binder. Renaming
  tests this with smaller displays. The first depth
  proof requires intervening binders to be absent.
* C167. The root and child classes are taken at one
  projected vector. Propagation through a neutral
  display never substitutes under a node. A class
  can have several parents or be its own descendant.
  Splitting the finite trees before assigning values
  avoids treating those coincidences as a recursive
  definition. The closed literals are essential
  for C155. The positive in C163 has the shared
  projection to its first field.
* C168. Two independent readings checked the small
  substitution and the universal premises. The Δ
  test rules out a head bound among a small term's
  own leading binders. Freshening rules out capture.
  Thus the new tuple case already had the old extra
  premises. Heights allow countably many premises.
  Using a single tuple per computation matters.
* C169. Every parameter has a literal representative
  by lifting through neutral substitutions. A proper
  matching core cannot contain a completion argument
  at its head because the added local would be free.
  Its old application prefix really was a subterm.
  Only a lower bound on the order of a new invisible
  slot is used.
* C170. The width bound uses the original G test,
  including under lambdas. Equality can emerge at
  higher widths. A bad profile survives truncation.
  After the first cut the residual field p I in the
  example does need the second increase. In the
  no-bad case the finite walk compares only smaller
  ranks. Literal systems must use a rigid first
  reading in testing arbitrary solutions.
* C171. Independent derivations agreed on transporting
  erasure, then reinitializing the description. The
  βη step applies only to the smaller-scope property.
  In a check with f,r,h at widths 3,0,1 and h I freed
  as p, deleting direct p can leave f p and f p r.
  Marking f p gives a letter of width **two**. Then
  f p r still has deficit one. A zero-width reset
  would invalidate removal of the root completion.
* C172. The independent construction of the capture
  test was read back against the written proof. Its
  hidden packet keeps every argument and the test
  parameter. The two observations allow use of one
  fixed operator. The mismatch case for E has three
  different cancellation arguments. The finite-list
  size bound is needed at ordinary E heads. An empty
  retained list and noncontiguous erased positions
  are allowed.
* All the original implications concern open identities
  with the parameters free and a closed candidate.
  On actual packed equations the free last name
  cancels, the common prefix is maximal, and the
  tuple theorem and C046 realize the one closed row.
  No cancellation at an arbitrary closed last name
  was used. The common truth procedure does not
  quantify over all closed probe rows.

## Sources and checks

| File | SHA-256 |
|---|---|
| [C166](../research/claims/C166.md) | `8104b3b8c92193c08bf3e28543ddefc90f875de4bb61453bbbd7e969c923e319` |
| [C167](../research/claims/C167.md) | `88f1810e7b3b12c3eb7ff9b6605011c078bcf1043adc0099cb378ed4c3aae4f3` |
| [C168](../research/claims/C168.md) | `7926c54be375070744761c8d3161ed695edae46263e8a511c12551a71342fd1e` |
| [C169](../research/claims/C169.md) | `beadc6fe2e0f94d7edbbd07b5e4bbd4df5c149dc146da59ad93104e035b47de7` |
| [C170](../research/claims/C170.md) | `83b5eff0545cc91a05f38b0fff146a45aa68a47e5a28d265ff3ce70df44b576a` |
| [C171](../research/claims/C171.md) | `9145be185c9ccbe20db262492cd8eb59cd072edac663eae7d7300e94043715b4` |
| [C172](../research/claims/C172.md) | `633820b841c7a349ebb918e14c4ae82aa862daf11cc5a1b9bcae3265b073180f` |
| [Procedure](../experiments/point_endpoints.py) | `5101877c8b7bc362569be52020ecb25a226c526b599537c1bdaaf9940a09fd5e` |
| [Tests](../tests/test_point_endpoints.py) | `cda479c422b5e6555695016bc68841a9f96b89d0033b1a8b52ac450a27a6acef` |

`python3 -m unittest discover -s tests -p 'test_point_endpoints.py' -v`
passed eight tests. A separate named β-reducer
checks expansions and both demands at 25 profiles
on 11 terms and compares all 121 ordered rule pairs
against the finite test. Other checks include a
two-edge connection, binder capture after inner
erasure, a failing restoration at width zero and
the old depth counterexample. Finite checks are
regression evidence. The decision and transfer
proofs above are ordinary mathematics.
