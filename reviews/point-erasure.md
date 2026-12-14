# Review of simultaneous erasure and finite comparison tests

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `ff0a7a858fd611e779f0096c49e7efd00c302888`

The review used independent AI readings, an integration
check of the arguments and hypotheses, and the kernel and
bounded checks below. External human review is pending.

## C102

[Claim](../research/claims/C102.md) · [Plan and sources](../notes/2026-12-14-point-erasure.md)

| Formal source | SHA-256 |
|---|---|
| [PointPending](../formal/FrontierResearch/Hierarchy/PointPending.lean) | `480bcb400a25e0493b113087f0481e9d8cc2cbd6d148a60ee5450dbe56b0abcb` |
| [PointPreserve](../formal/FrontierResearch/Hierarchy/PointPreserve.lean) | `09eb1c651a1c79eb1fd48e24501df65925b2ffc282b2521ce0e741e7fcf514f0` |
| [PointTerminalEta](../formal/FrontierResearch/Hierarchy/PointTerminalEta.lean) | `42f5d296f575460cfeb02ca08cdc6e97b59de900524ccd03d61f85fe0cf28354` |
| [PointSpread](../formal/FrontierResearch/Hierarchy/PointSpread.lean) | `07293e9f1106a9efd5eaefc2b7db61f38d1832e4cda68710439ecee86c897ee9` |
| [PointDisappear](../formal/FrontierResearch/Hierarchy/PointDisappear.lean) | `f8cba25d9d1d8b4ae81d6803edc9ce33e4a3f892893434f13644ef81031f3daa` |
| [PointFilling](../formal/FrontierResearch/Hierarchy/PointFilling.lean) | `c3a7c6ae33bf6fd63c88ecb0c29a13514e8dd9e7d2451b1c934baf76c33edad3` |
| [PointPerpendicular](../formal/FrontierResearch/Hierarchy/PointPerpendicular.lean) | `a1c4781eb3563b20be4f9843d31f42042f4ee149a2dcd30d51c60ddebc6fb411` |
| [PointUniformErase](../formal/FrontierResearch/Hierarchy/PointUniformErase.lean) | `78a1e001cb8027efa9c8112fa66830890a57a2b61d6a26329a0feacea88f1070` |
| [PointPackedErase](../formal/FrontierResearch/Hierarchy/PointPackedErase.lean) | `790de3e225031fa94617a6ca96edde54c39841501f2c1e5ba0d64a5a0469af3b` |

Review checked all nine modules. Erasure has a fixed retained
scope. The witness for each external index in Lines must
omit all external names up to β. The perpendicular lines
argument comes from Endrullis and de Vrijer. The mask at
a wildcard may cover a lambda whose leftmost variable is
external. Projection hides a newly activated application,
and replay moves through contraction of such a lambda
by retaining the mask on the reduct. A common development
is reached before examining the first external occurrence.

The second judgement in PointPending has no value equality
premise. Instead an occurrence of Pending at the body of
a marked binder supplies lambda exposure on disappearance
of the marker. The proof uses Classical.choice through
classical contradiction at the application rule. Every
inserted binder is fresh for the subterm being expanded.
The claim now states the scope and freshness explicitly.
With capture the assertion could fail. When comparing
two different wildcard fillings, apply the final-slot
lemma to each side and the filling lemma between them.
The common padded term hypothesis of endpoints alone
would be too strong.

The two inner variables on the arms of PointPackedErase
are bound locally. The list order is reversed on both
sides. The first marker index is n+1 at arity n+2.
The last index is zero and rigidity is needed there.
For example an outer value λu.I accepts any singleton
test, including the pattern y and first reading I.
The latter does not erase y. These readings are possible
by the marker decoder.

## C103

[Claim](../research/claims/C103.md) · [Decision rule](../experiments/point_erasure.py)
· [Finite tests](../tests/test_point_erasure.py)

An independent review supplied the use of a rigid cell
around each selector and the stored entries. Another reading
checked the final proof and code, especially repeated heads,
the final slot deficit of one versus a larger deficit,
and the difference between typed test arguments and
ordinary wide tuple constructors. An input at a shorter
arity can fail to reach the selector, so omitting the stored
fields would lose the proof of injectivity. At a longer
arity the outer cell has already made the head rigid.
The same cell is available as a small term in C088.
The implementation of the record test takes neutral
equation bodies. The argument on parsed forms in C103
also allows outer lambdas.

The tests instantiate the handlers in named syntax using
the independent reducer from experiments/open-inputs.
The cell is represented by a fresh free B and the node
tag by J. This is a check of the trial calculations.
It does not execute a general typed fixed point or
establish the universal quantifier. The tests include
14 mismatch paths, earlier and later binder heads, a
repeated head, and a field retained between two erased
arguments. For the latter, padding λx.x I by two arguments
does not change its record. Further η-expanding the first
added argument changes it.

## C104

[Claim](../research/claims/C104.md)

Read C095 against each possible orientation of a loss
witness. The absence of a bare whole side is essential.
The two translations return neutral normal bodies on
those witnesses. The additional arguments in the Simple
proof always start with E at a formerly passive name.
C085 leaves that call unselected since E has external
head a. The independent proof check also observed that
the width k need only bound the head position, giving
the infinite family now stated in the record. At X=I
the two boundary examples reduce to λz.z y and y.

## Validation

Lean 4.33.1 with one thread, local tree on the base above.
`lake build`, `lake env lean AxiomAudit.lean`,
`python3 scripts/check_formal.py` and
`python3 scripts/standalone.py --check` passed. All 2,288
earlier entries retained their axiom sets. The new total
is 2,359 declarations across 224 modules. Both fresh
kernel replays passed. These checks cover C102's formal
statements. The finite trial construction, syntax procedure
and preservation of both predicates by Z and W are ordinary
arguments, with no claim of formalization.

Using Python 3.13.13, `python3 tests/test_point_erasure.py`
passed all four tests with 150 steps per reduction. The
tests would raise an inconclusive result on exhaustion.
There is no random input or numerical search cutoff in
the decision procedure.

| File | SHA-256 |
|---|---|
| [C102](../research/claims/C102.md) | `a9f6fb2481b7e1e8ba2b4248e93fd9f3af1cd72c2fbf3f7918044878d0e6a54e` |
| [C103](../research/claims/C103.md) | `f8dfa8bb5d179ff49008f55cc1c045262ac9862311f16f484d42b0d21ec78507` |
| [C104](../research/claims/C104.md) | `3a52b07adbaf304b0a8c1f474df1925a1189920432ca6921362d7f23fa36a536` |
| [Decision procedure](../experiments/point_erasure.py) | `5b21f00c0d9aef50cea920d04cfa1ed228b6f30a3fd3f39af67c219fe3819023` |
| [Bounded checks](../tests/test_point_erasure.py) | `66390c84c9142d95d5124f76e7067e451edf54b4b0e5ce028eac1456f53791ff` |
