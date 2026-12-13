# A Lean companion for the βη reading

[Variant.lean](Variant.lean) is part of the shared Lean build. Its source
matches the eight code blocks in the [original companion](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/a6ecfd2ce1c41fedb5e1ee1c3bec4f2b38306f81/formal/FrontierResearch/BetaEta/Variant.lean.md).
Run `python3 scripts/check_formal.py` at the repository root for the full
audit and replay, or `python3 experiments/beta-eta/verify.py` to check this
module in isolation.

The first section defines the least βη congruence. The η rule uses weakening
to make its fresh-variable condition explicit.

[Eqv](Variant.lean#L10)

## Distinct normal forms

Use parallel βη steps. To join the overlap at (λx.f x) a, both branches
are steps from the strictly smaller term f a, by parallel substitution.
At λx.(λy.p) x, opening the abstraction gives a step on λy.p.
A step cannot introduce dependence on a dropped variable.

[Step](Variant.lean#L64)

## Contract only inside the stripped body

A β-normal η redex has a neutral operator. Contracting it preserves
β-normality. The function below leaves the indicated prefix outside its input.

[contract](Variant.lean#L321)

## Separate states even modulo βη

The construction below follows [Machine.realize](../Machine.lean) and
[Graph.model](../Realize.lean). Their stated β-injectivity would be too
weak. Here we keep the classifier from the proof. Given two distinct states,
it returns the two different projections. The transitions still use β alone.

[separatedStates](Variant.lean#L380)

## Closed probes and the ordered classification

The normalised code here is the repository's β-normal deed. We do not
recount the prefix as part of encoding. For a given prefix, changing both
terms by βη conversion inside the code cannot change the answer.

[finite](Variant.lean#L535)

## Decide inclusion of the complete closed encoded sets

True comparisons from a given βη assignment can be replayed in β on
the shortened bodies. For the converse, solve the β graph on separated
states. This decides an implication with four bodies as input, without
testing conversion of a given candidate.

[readAny](Variant.lean#L654)

## Fixed arities and collisions

A decoder reads a common number of arguments. Comparing different lengths
amounts to padding the shorter body first.

[controls](Variant.lean#L718)

## Why the first reading may have to change

Only this application takes Plotkin's ω-incompleteness pair as a hypothesis.
Cancel the fresh head by a common reduct. No cancellation at an arbitrary
closed second entry is used.

[Step.eqv](Variant.lean#L754)
