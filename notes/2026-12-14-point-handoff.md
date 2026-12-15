# Individual recovery · 14 December 2026

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [Question Q008](../research/questions/Q008.md) · [Receipt](../results/point-2026-12-14.json)

**Open.** On closed β-normal inputs of any exact
common arity ≥2, with shared admissible markers
and β equality, the set of individually recoverable
closed X is [Π⁰₂-hard and in Π⁰₃](../research/claims/C067.md).
At arity one every X works. [C072](../research/claims/C072.md)
reduces every higher common arity to two with
the very same X. The tail variables stay free
in the original comparison at X. Equality of
encoded solution sets tests agreement on all
closed probes, equivalently on η-free deeds.
The [adaptive search theorem](../research/claims/C065.md)
has different quantifiers.

## What would close the gap?

**Elimination.** A positive answer to Q008 would
give Π⁰₂-completeness. [Simple](../research/claims/C080.md)
is necessary and [Π⁰₂-complete](../research/claims/C081.md).
The new results construct closed rows that solve
a true positive equation and reflect all normal
comparisons to a given Simple solution. Thus
inclusion from the encoded positive implies the
original implication at X. This is stronger
than needed for that positive. A failure just
for strict inclusion would not refute recovery.

* [C186](../research/claims/C186.md) permits any
  internal lengths for one curried neutral law
  on parameters alone. The packed *inputs* still
  have equal maximal arities. There is also a
  [tuple version](../research/claims/C180.md).
* [C190](../research/claims/C190.md) and
  [C196](../research/claims/C196.md) allow systems
  with permuted projections under their stated
  hypotheses. At finite order a true law changing
  length forces projections. A repeated window
  of these projections suffices for the reader
  by [C194](../research/claims/C194.md). At infinite
  order a state for a right congruence of words
  accepts arguments one at a time.
* [C197](../research/claims/C197.md) excludes **every**
  finite permutation action of C188 on the full
  triples of a specific two-law system. Its
  proof uses a strict increase of binder counts
  around a proposed finite cycle.

**Hardness.** Comparing encoded sets to a fixed
equation is [Π⁰₂-complete](../research/claims/C164.md)
even at arity one. It does not follow that a
hard instance gives a loss at a candidate that
could witness the missing individual lower bound.
[C165](../research/claims/C165.md) explains why one
such reduction gives no discrepancy at unsolvables.
The fixed positive of [C163](../research/claims/C163.md)
allows a hard inclusion test but [transfers
against every negative at Simple](../research/claims/C167.md).
A [Π⁰₃ lower bound with the first reading fixed](../research/claims/C084.md)
concerns a different problem. A reduction to
individual recovery could be [forced into Simple](../research/claims/C113.md)
by reindexing. No unrestricted Π⁰₃-hardness proof
is known here.

## Next test

Pack the two laws of C197 under the last free
name as specified there. Can one solution of
both laws reflect a given failed normal comparison
at a Simple X with three live fields? The direct
version and its Church-tuple version each use
two input binders. A route using an arbitrary
rigid quotient at the first law would have to
explain how the second can still access its data.
The finite permutation strategy fails even if
the feature and extraction programs may diverge.

For **equality** of encoded sets, [C095](../research/claims/C095.md)
already settles the fully abstracted packing because
the final name occurs only at the root. Use the
[variant keeping b free](../research/questions/Q008.md#keeping-equality-of-encoded-sets-in-view)
inside the first law to test actual individual
recovery. This keeps its original truth and changes
the encoded comparison.

## Verification and handoff

Local branch `codex/tlca-24-20261214`, starting at
`7382cf5cfcd4e95e918e451640e6a83fce570751`.
The final continuation after `54d0b00` includes
the overlapping call and fixed equation arguments,
the [reversible kernel](../research/claims/C173.md),
and the new transfer results. The latest research
revision in this receipt is
`8367e9894e61814dd9c4bf5ffcfd7ce46dbf2a91`.

Run the following in clean committed source copies
with a fresh output path outside each copy. The
first command was run at `13885d5` with Lean
4.33.1 and one thread. The second was run at
`8367e98`. Both used Python 3.13.13.

```sh
python3 scripts/reproduce.py --output "$FIRST_OUTPUT" --formal
python3 scripts/reproduce.py --output "$SECOND_OUTPUT"
```

Both passed. The test counts were 124 and 129.
E001 and E002 passed including one expected
UNKNOWN. We verified the two manifests against
their respective committed sources. Comparing
the earlier manifest against the later working
tree would instead flag the intervening changes
starting at STATE.md. All formal and checker
files are identical across the two manifests.
The modular replay at the first revision covers
3,013 declarations. All 2,945 audited at
`54d0b00` retain their exact dependencies.
A separate standalone replay on the same formal
sources also passed. C173 is kernel checked.
C174–197 are ordinary proofs. No new axioms or
proof holes were introduced.

See the [reversible](../reviews/point-turns.md),
[unequal-length](../reviews/point-tails.md) and
[simultaneous](../reviews/point-orbits.md) reviews
for the repairs, tests and limits. These include
independent AI readings. Human review is pending.
The local research handoff leaves integration
and publication separate.
