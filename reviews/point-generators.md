# Review of application induction and retaining probes

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `5f7de90eadd9e164b84a434724ae9ffc3ae50f0b`

[Route, failed attempts and repairs](../notes/2026-12-14-point-generators.md)

Ordinary proofs. Independent AI readings plus local
source review. No claim of human review, priority or
new Lean verification at this step.

## Equational generation

* C138. Three readings checked stability of the
  saturation rule under related substitution and
  its orientation, left reduction and the use of
  confluence on marks. Agreement of partial readings
  alone does not prove simultaneous coverage. The
  note records an example and a separate failure of
  exchange in the ordered algebra.
* C139. Two readings checked the strengthened premises.
  The common refinement takes the union after
  transporting finitely many markings to a common
  reduct. When a rigid head is an ordinary name,
  it may later become a lambda. The separate copy
  derivations are strict premises in the induction.
  Left reduction can increase proof height, so it
  precedes this induction.
* C140. An independent construction using two stages
  of marking prompted the more general proof. The
  additional names are identified only **after**
  the interior induction. The test uses arbitrary
  tuples, including after applying Φ. The second
  stage needs only one fresh occurrence on the left.
  Independent checks also led to the weakening from
  absence to individual erasure. Rechecked the
  confluence step in both transports on the final
  version, and the application in C141.
* C141. Freeze just one constant at the second
  transport. Its frozen packet stays rigid when
  the distinguished position is below a binder.
  The different generator families need agree
  together only at the final simultaneous freeze.
  The slot count uses **essential** support. Two
  readings also checked arbitrary activation in
  the proof context versus passivity in the cores.

## Two comparison theories

* C142. The display enumeration uses a parameter
  for the candidate, so no quotation step is needed.
  The test at a free name uses cancellation before
  any substitutions. The independent reading checked
  the closed display condition separately under
  free and tagged readings and at unused binders.
* C143. Corrected a local qualification after review.
  A switch at an outer node can already change
  because r=p changed recursively, even for s=I.
  Work at a first discrepancy. Bound the exceptions
  using the actual tag names across disjoint batches,
  with local names counted relative to each subdisplay.
  A global bound b gives an exact member in any b+1
  batches. No way of selecting the member is assumed.
* C144. Independent review checked reconstruction at
  all n including zero, both directions for the
  finite questions, unrestricted readout on retaining
  probes and simultaneous injuries in the cofinite
  reduction. The lower bounds use actual η-free
  witnesses at the exact arity. In both constructions
  disjoint batches permit effective enumeration of
  the probes, without a uniform convergence claim.

## Executable regressions

Run `python3 -m unittest discover -s tests -p test_point_generators.py -v`
at the root. All four tests passed with Python 3.13.13.
No random sampling. The [procedure](../experiments/point_generators.py)
uses the ternary original theory or the binary one
with a supplied finite list of public columns. The
[tests](../tests/test_point_generators.py) also use
the existing [named implementation](../experiments/open-inputs/check.py).

* Arity 2, 3 and 6 and column 0 through 5. Check
  closedness, normality and absence of η-redexes.
  Apply the raw codes to symbolic projection tables
  and closed deeds. Compare to direct substitution
  with a 300-step limit.
* Compare the public shape test against the literal
  projection equation on 175 pairs with a 100-step
  limit. Check the scope of payloads also under
  external binders. No inconclusive comparison
  counted as an answer.
* Include nested operator equality at a switch,
  partial and excessive application, an internal
  η-redex, invalid syntax and invalid columns.

These checks cover finite syntax and marker examples.
They do not simulate the fixed points, certify the
unbounded reductions or decide [Q008](../research/questions/Q008.md).

| Source | SHA-256 |
|---|---|
| [C138](../research/claims/C138.md) | `6f7266a1727142c54daa2fc36ba655dc71de10a6fc60c51ddf85dbd7a866197c` |
| [C139](../research/claims/C139.md) | `df4bcf8712b19a7c2534578de89d2f0e2bb90bc56bd3016620fd2811d383dcff` |
| [C140](../research/claims/C140.md) | `ecb27b8992ccfaeb9c88b0fe8a9ba73f495b289743e1256133ad1b525b1aa81a` |
| [C141](../research/claims/C141.md) | `34a36ad69c133cdcdd8b222b93dd514ff76388368b49fae5651369c1425c94bf` |
| [C142](../research/claims/C142.md) | `a2e14fb84cd4b120b033a4af7cbd0b633b12d85adc5f637a036882e0ad9b8e20` |
| [C143](../research/claims/C143.md) | `6ab0f73bef3e02b34a53c1078e423e537b6ad776ffe055c233fc35fc180717b9` |
| [C144](../research/claims/C144.md) | `ee51a0f6b5d135020b930dda195b3e47b6c1e206ecc45bd8254d5826ba164afb` |
| [point_generators.py](../experiments/point_generators.py) | `a55dea4bebc57c27b875e41bac462b036562e290d344da6e70a208dd3cdc6a2f` |
| [test_point_generators.py](../tests/test_point_generators.py) | `99d13dbe62db293cdfabbcd9165b353dab222b18d56d359416c2258ad493640c` |
