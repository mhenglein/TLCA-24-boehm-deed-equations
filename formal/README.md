# Check the proof

With Python 3.11+ and Lean 4.33.1 including Lake and leanchecker on PATH, run from the root.

```sh
python3 scripts/check_formal.py
```

There are no package dependencies. The command checks the version, builds the library, checks each exact axiom set in [audit.json](audit.json) against [AxiomAudit.lean](AxiomAudit.lean) and runs `lake env leanchecker --fresh FrontierResearch`. This replays the aggregate and imports in a new Lean kernel environment. It uses the same Lean implementation. The aggregate is the audit entry module for all 268 declarations, including nine proof-valued structure projections.

## Whole closed solution sets

Start with [Determines](FrontierResearch/Rows.lean#L190) and [classification](FrontierResearch/Rows.lean#L206). The first quantifies over four bodies with the same m and a single shared marker environment. The second assumes positive m and admissible markers. The marker predicate checks closedness, beta normality, absence of eta redexes and pairwise syntactic distinctness modulo alpha. These are exactly distinct closed beta-eta normal forms. Equality in the equations uses beta alone.

- [counterexample](FrontierResearch/Rows.lean#L172) picks the three bodies for n+2 slots before quantifying over marker environments. The agreement uses only closedness of their first n+2 entries. The separate [normalization proof](FrontierResearch/Normal.lean#L105) yields actual deeds for admissible markers.
- [agreeAt](FrontierResearch/Rows.lean#L95) needs just a closed second argument. [originals](FrontierResearch/Rows.lean#L117) quantifies over closed X. [controls](FrontierResearch/Rows.lean#L152) checks an accepted and a rejected constant test. [oneSlot](FrontierResearch/Rows.lean#L195) proves the unary boundary.
- [Plotkin.witness](FrontierResearch/Plotkin.lean#L149) takes a stream. [Programs.enumeration](FrontierResearch/Queue.lean#L139) supplies it using [Basis.complete](FrontierResearch/Basis.lean#L44). [Trace.separate](FrontierResearch/Trace.lean#L382) proves the unequal open instances by incompatible properties of all reducts. There is no residual stream, decoder, confluence or omega-incompleteness hypothesis in the counterexample.

## Earlier recovery criteria

- [deedCriterion](FrontierResearch/Criteria.lean#L39) quantifies over two normal bodies, a common positive prefix, a closed candidate, markers and a closed decoder. [identityDecoder](FrontierResearch/Criteria.lean#L57) and [selectors](FrontierResearch/Normal.lean) instantiate the last two assumptions at every positive arity. [recovery](FrontierResearch/Recovery.lean#L118) gives the simpler direct table.
- [Syntax](FrontierResearch/Syntax.lean) uses untyped de Bruijn terms. Scope n bounds free indices. Renaming and simultaneous substitution lift under binders. [Beta](FrontierResearch/Beta.lean) proves that the least beta congruence equals joining by finite runs of parallel beta. No eta conversion is in that relation.
- [Table](FrontierResearch/Table.lean) reads slots from index m-1 down to zero. [Recovery](FrontierResearch/Recovery.lean) opens the remaining binders after the first substitution. [Normal](FrontierResearch/Normal.lean) checks the code up to beta equality with a normal form, the deed predicate, and injectivity for one common arity. Its eta check excludes exactly a body of the form shifted function applied to index zero.
- [Uniform](FrontierResearch/Uniform.lean) proves the bound and reflection lemma for arbitrary open terms. [Stable](FrontierResearch/Stable.lean) needs normal forms of both residual bodies for its simpler test. [Limits](FrontierResearch/Limits.lean) checks the examples and conditional transfer of Plotkin's result.
- [Paper](../output/pdf/deeds.pdf) and [source boundaries](../sources/README.md). The first paper uses external finite separation for general decoding and Plotkin for a pointwise example. The [follow-up paper](../output/pdf/whole-relation.pdf) and its Lean proof construct the term for the stronger negative result directly.
