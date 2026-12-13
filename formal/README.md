# Check the Lean proof

From the repository root with Python 3.11+ and Lean 4.33.1 on PATH, run

```sh
python3 scripts/check_formal.py
```

This builds [the aggregate](FrontierResearch.lean) without any package dependencies. [AxiomAudit.lean](AxiomAudit.lean) reads the compiled modules and lists each theorem with a Lean source range, including proof-valued structure projections. The [checker](../scripts/check_formal.py) compares all module names, theorem names and exact axiom sets with the checkout and [inventory](audit.json). It rejects project axioms and unexpected or absent declarations. The allowed foundations are propext, Quot.sound and Classical.choice. The checker then runs `lake env leanchecker --fresh FrontierResearch`. This replays the constants in a fresh environment using the same Lean kernel.

The audit covers 262 named theorems and nine proof-valued projections. It excludes internal generated declarations without source ranges. The kernel replay also checks imports. Definitions and the relation to the original question still need mathematical review.

## Read the statements

| Question | Declaration and scope |
| --- | --- |
| What is equality? | [beta_iff](FrontierResearch/Beta.lean#L131) relates parallel joins to the least beta congruence, including under lambdas. |
| What is an input? | [Input, Deed and Markers](FrontierResearch/Normal.lean#L13) use de Bruijn syntax. Index 0 denotes the innermost binder. [normalize](FrontierResearch/Normal.lean#L105) gives the actual deed. [injective](FrontierResearch/Normal.lean#L186) fixes arity and marker list. |
| Which test reads the slots? | [generic](FrontierResearch/Recovery.lean), [viaReads and identityDecoder](FrontierResearch/Criteria.lean) and [selectors](FrontierResearch/Normal.lean#L32). Only the general decoder existence proof uses external finite separation. |
| Is one occurrence enough? | [oneFree](FrontierResearch/Sharp.lean#L63) applies a closed term to one free variable. |
| How many closed tests? | [fixedTests](FrontierResearch/Fixed.lean#L139) quantifies over inputs after defining both closed tests. [optimal](FrontierResearch/Optimal.lean#L77) defeats any single test at the identity even if one reverses its bit. |
| Do all answers suffice? | [Determines](FrontierResearch/Rows.lean#L190) compares four inputs. [classification](FrontierResearch/Rows.lean#L206) gives the exact arity boundary. [counterexample](FrontierResearch/Rows.lean#L172) hides the identity class versus none. |
| Can the loss be arbitrary? | [universal](FrontierResearch/Universal.lean#L159) supplies full inputs and normalized deeds. [equation](FrontierResearch/Universal.lean#L178) quantifies over arbitrary terms with at most one free variable. [packInj and controls](FrontierResearch/Universal.lean#L197) check reflection, rejection and acceptance. |
| What if inputs are eta-free? | [failure](FrontierResearch/Slice.lean#L22) fixes the first entry. [obstruction](FrontierResearch/Eta.lean#L96) concerns equality of terms. Neither settles [Q002](../research/questions/Q002.md). |

## Proof dependencies

- [Syntax](FrontierResearch/Syntax.lean), [Table](FrontierResearch/Table.lean) and [Recovery](FrontierResearch/Recovery.lean) implement simultaneous capture-free substitution, projection selection, and opening and closing the tail binders.
- [Uniform](FrontierResearch/Uniform.lean) lifts reductions through tags and bounds parallel rounds. [Criteria](FrontierResearch/Criteria.lean#L39) states the proof-length certificate for the unreduced code. [Stable](FrontierResearch/Stable.lean) derives the earlier bounded normal-form criterion from the stronger [oneTag](FrontierResearch/Fixed.lean).
- [Basis.complete](FrontierResearch/Basis.lean#L44) and [Programs.enumeration](FrontierResearch/Queue.lean#L139) supply all closed terms up to beta conversion. [Plotkin.witness](FrontierResearch/Plotkin.lean#L149) uses the stream. [Trace.separate](FrontierResearch/Trace.lean#L382) rules out a common reduct at a fresh variable. These are internal constructions.
- [Compiler](FrontierResearch/Compiler.lean) guards every application under binders. [Rows.cancel](FrontierResearch/Rows.lean#L50) decomposes rigid applications. [Universal.atRigid](FrontierResearch/Universal.lean#L79) gives an exact equivalence, including both directions of the reduction.

## Standalone check

```sh
python3 scripts/standalone.py --check
```

The [builder](../scripts/standalone.py) traverses the import graph once, strips the local imports and emits the same definitions and proofs in dependency order. It fails on an unknown, cyclic or omitted module. The command checks the generated file in isolation with warnings as errors, then replays its compiled module. Run `python3 scripts/standalone.py > TLCA24.lean` outside the tracked source paths to save a copy. With the release file and Lean 4.33.1 the command `lean -DwarningAsError=true TLCA24.lean` checks it without Python or Lake.
