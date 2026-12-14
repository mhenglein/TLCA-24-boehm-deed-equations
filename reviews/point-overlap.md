# Review of overlapping prefixes and fixed premises

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `d14bfc4382c9fdd2cb07235b1fc994d91658f482`

[Approach and repairs](../notes/2026-12-14-point-overlap.md)

## Readback

Ordinary proofs with independent AI construction and
review. No new Lean results or outside human review
are claimed for this group.

* C159. Every overlap respects both arities, including
  duplicate prefixes. At a join the shorter reading
  supplies parses of the excess fields with no free
  reference to the surroundings. Conversely each
  parsed overlap is a context equation valid at the
  tuple, after inserting all required arguments.
* C160. Two independent readings checked the label
  argument for one law. The inserted node is rigid
  at every full application, with the children
  substituting under arbitrary local binders. One
  row can be fooled by a literal Ω W. A second
  forces the intended head. At a crossing first
  recover the terminal shapes. For b,ηb the two
  orders differ, so every other row must also
  authorize the crossing. For multiple premises
  use node nesting depth. A proposed two-row
  extension fails on the two displayed product
  tests. The pigeonhole step leaves at least
  g^(n−1)+1 rows for the induction.
* C161. Initially the sixth guard with Y exposed
  was thought to give P Z_C=ηQ. It gives only
  η(P Z_C)=ηQ. Included the exceptional case of
  Q exposing a lambda and checked the remaining
  rigid cancellation and order-one argument.
  The halting targets have Q=c rigid, so they are
  unaffected. A reduction to I lifts through
  frozen tail substitutions without a symbolic
  normalization theorem for arbitrary applications.
* C162. Under the width-one expansion at b the
  ground rule cannot use a newly supplied argument
  in place of either b-free abstraction. A second
  solution with b rigid detects a bare expansion
  difference left by the ground check. The law
  with b,ηb has another high-order branch. The
  C160 rows test exactly the low-order obligation.
  These are claims about forward inclusion.
* C163. The normal compiler has d I at the final
  position. I and L both supply the required I
  there. The inner equality uses the equivalence
  at a *common* first coordinate t. The second
  controls at h cannot agree at a rigid B unless
  the two inner results agree. The actual codes
  permit all the required closed assignments.
  Unlike the comparison in C068, the fixed clean
  premise does not depend on the enumeration.
  C155 and erasure under expansion exclude this
  obstruction at Simple.

## Finite evidence

The named β-reducer checks the overlaps at the original
tuple, a positive target, the missing escape example,
literal forgery of three labels, and both compiler
branches on sixteen ordered pairs. Normality, counting
η-redexes before and after abstraction, all parameter
uses and actual projection markers are checked on the
encoded examples at arities 2,3,5. A first comparison
of fully instantiated wrappers timed out at 600
reductions in a program body. This was UNKNOWN.
The test now checks the literal outer contraction
of the wrapper and the reductions of the closed
marker applications independently, avoiding the
need to normalize a possibly divergent body.
All five groups pass. The checks do not evaluate
the infinite enumeration or prove the general bounds.

| Source | SHA-256 |
|---|---|
| [C159](../research/claims/C159.md) | `d51b9780eb9bc77897af0416d317129185d449585263568a6bbc97d5b1e40e5c` |
| [C160](../research/claims/C160.md) | `c914fd962a60d32bd3f850d793c7fb77c51c8525e635e10a98c331b2918fb7c8` |
| [C161](../research/claims/C161.md) | `dcb8637d002d9e26f3aacf0fc3aa694062edeea4a214bb271a3359049ab8eb16` |
| [C162](../research/claims/C162.md) | `52a870e727b5fdf0695239c71513ae8e5a9be268bc0598766b509f9cf7c005ac` |
| [C163](../research/claims/C163.md) | `89fe4080233179c310fe995a9f30b2f2ebfd0b6616d7b35efc10e91ad90e2d27` |
| [Tests](../tests/test_point_overlap.py) | `c77cb4f9a0390bb14b8077d9c51253130611678ec87adac9d50975a0f263d22d` |

Python 3.13.13. Ran `python3 scripts/research.py build`
and `python3 scripts/check.py --experiments --receipt work/overlap-research.json`.
Registry, index, 105 tests, E001 and E002 PASS,
including expected UNKNOWN. Formal check NOT RUN
on these prose and test changes.
