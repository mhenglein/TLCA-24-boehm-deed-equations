# Certificate proofs and genuine inputs

Internal AI reviews on 14 December 2026. Neither is external peer
review. The reviewed changes were the working tree on b6b18cd,
committed at [26dcb50](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/26dcb500a81bca56f584c795ecbbe5bc65891707)
with the [first milestone](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/bf7da6f405739a0a165198eb1f9818e2ce7fcb4e) as an ancestor.
The replies below refer to this proof revision. Editorial expansions
follow that review. They were not in the original reading.

## First mathematical reading

The first reader saw the original statement and the ordinary proofs
of C062–C065, without Lean or prior reviews. They reconstructed the
one-bit path, the two instance-dependent tests, forced tags, numeral
test, period invariant and prime-divisor argument on the actual run.
They found no direct counterexample but judged the text insufficient
for publication. The lead made the following changes.

- **Guard stability, high.** The old argument lacked the explicit
  closure induction. [C064](../research/claims/C064.md) now distinguishes
  the mark case under substitution, internal contraction, reduction
  under binders, and the root step duplicating or dropping a marked
  subterm. A preserved mark need only have its argument in the given
  β-class. The right reduct gives the other half. The formal proof
  uses [Guard](../formal/FrontierResearch/Certificate/Guard.lean).
- **Head computation, high.** Expanded the simultaneous cost identity,
  the two induction measures and the case where replacing s by I
  creates the redex. The reader's reconstruction went directly from
  application behavior to equality of N with a numeral. β does not
  justify that inference by itself. The equation on the entire pair
  and its second projection supply this step. See
  [Simulate](../formal/FrontierResearch/Certificate/Simulate.lean),
  [Numeral](../formal/FrontierResearch/Certificate/Numeral.lean) and
  [Solutions](../formal/FrontierResearch/Certificate/Solutions.lean).
- **Strong reduction, medium.** Defined the stopping point for the
  prefix count explicitly and applied Church–Rosser. See
  [ReturnDvd](../formal/FrontierResearch/Certificate/ReturnDvd.lean).
- **Prerequisites for C063, medium.** The short ledger proof uses the
  earlier Plotkin and faithful-operator constructions. Tags do not
  preserve normality. It now proves that images are fixed by parallel
  reduction and parse uniquely. See [Fixed](../formal/FrontierResearch/Fixed.lean).
- **Arithmetic, low.** [C065](../research/claims/C065.md) now explicitly
  distinguishes the chosen return dividing M and the prime dividing M+1.

## Independent definition review

A separate reader traced CleanInput, both Domain predicates, Original,
HasSolution, Single, Promise, Returns, oracle, Prime and the actual
strategy quantifiers. They accepted the two-test upper bound and the
divisor and adaptive theorems, including open substitutions and no
normalization assumption on candidates. Three clarifications follow.

- The reader challenged the formal coverage of open one-bit tests.
  The packaged lower bound uses closed lists. The earlier
  [mimic](../formal/FrontierResearch/Certificate/Lower.lean#L45)
  already quantifies an arbitrary probe. The [claim](../research/claims/C062.md)
  now points to both statements. No extension to open input terms follows.
- Zero is outside the positive divisor theorem. At zero both sides are
  definitionally identical, so reflexivity suffices even on open X.
- The inputs are wholly βη-normal. For admissible markers, the
  [normalization theorem](../formal/FrontierResearch/Normal.lean#L106)
  proves a closed β-normal deed. No η-normality of the encoded term
  is needed or claimed.

## Integration

The first worker on the head calculation stopped with a local draft
and two unfinished cases. The integrator defined the occurrence count
as a special weight and proved both cases. The cycle worker supplied
[b6b18cd](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/b6b18cda6d028070c2d9e57463d3b90038fd7570) for the operator and
its unfolding. Only that commit was incorporated. The integrator
proved the strong reduction and divisibility invariants separately.
Both worker checkouts were preserved. No gaps from exploratory drafts
are imported.
