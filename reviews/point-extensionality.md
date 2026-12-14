# Review of residual complexity and restrictions on reductions

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `d5b2398cbdcfd9eb01218151772948786199ea6a`

The [investigation](../notes/2026-12-14-point-extensionality.md)
records the plans, alternatives and limits. Independent AI
proof readings and integration review covered the following
claims as ordinary mathematics. No new Lean result is
asserted. External mathematical review remains pending.

**C111.** The arity-two input is clean and the reader has a
single stationary redex. Node cancellation uses the first
field only. The disagreement with a missing literal survives
even after adjoining the final binder. The alternative fixed
candidate uses a longer padding when the input varies.
In the machine, the state selector must follow the stacks.
The last activation arguments prevent early contraction
even under binders during a nonemitting transition. The pop
passes an extra activation to the chosen branch. The grid
argument permits reductions in discarded payloads.

**C112.** Independent searches can be retained because the
exposed pairs never apply their fields. The proof of the
prefix property uses the grid at a finite path followed
by one more parallel step. Confluence suffices between
the generated code and the desired search. Failed searches
advance to checkpoints without incidental Ω. The negative
case chooses a closed normal T outside finitely many
subterm constraints, including the fixed outer reader.
Its normality and closedness were made explicit after review.
Adding the independent generator preserves this avoidance
along a cofinal family, while ensuring repeated generation.

**C113.** The two programming languages support the indicated
specialization. In the primitive recursive case the expression
is copied into the new code. Bounded simulation of the
condition is sufficient even when the map to X is only total
on the source syntax. A stalled clock gives a good source
in either case, so it cannot stall. The conclusion about
fixed pairs is individual. The reindexing need not work
for all pairs of equal observation simultaneously.

**C114.** The split sees a neutral argument before a receives
X. A head outside its own binders remains unselected. The
head-normal case follows by the common list in C051. The
empty tuple is covered. The two branches of the self-search
exclude both kinds of match even when both are semidecided.
The listing of equality interfaces explicitly includes the
tuples after a review clarification. Having a closed
representative does not provide the discriminator.

All uses of Point are on the original open bits and the
actual encoded observations of the cited claims. None of
the four results settles the higher or lower bound for
that predicate. They neither assume nor imply a new
adaptive testing result.

| Claim | SHA-256 |
|---|---|
| [C111](../research/claims/C111.md) | `90ee3805de4fbde61a41422cf4a01e6a6f6f38d9098f577fc5d492e18bf478ae` |
| [C112](../research/claims/C112.md) | `a71ad383a963571a78439c709f4d17d58d1dd7e3c3c09fdce03fcb50afb8b555` |
| [C113](../research/claims/C113.md) | `db23094aefc955f0f12326a7295562b33b5435e1117ea94059cbab14610e94c9` |
| [C114](../research/claims/C114.md) | `f9cefb5e8a46007e9ade6372847acfc6a0eb0b1221f564b15fd627d23262414a` |
