# Review of the context criterion and application induction

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `8f44d12a42839961773db10b7ecfbd7181839b03`

[Proposals, revisions and scope](../notes/2026-12-14-point-release.md)

An independent AI reading suggested the erasure proof
for several guards under rigid unsolvable cores. Another
checked the revised argument removing those hypotheses
and read the first four Lean files. I checked the final
formal erasure bridge, the de Bruijn encodings and
the ordinary instantiation. Outside human review remains
pending.

* C148. The fixed name in an assumption fills every
  free index. Other parameters are therefore bound.
  Its index changes when a contextual proof enters a
  lambda. In the substitution lemma only the right
  substitution needs to fix the name. The law step in
  Follow.consume adds the actual argument on the right,
  allowing an arbitrary law under a root contraction.
  Paths give both directions and the use derivation gives
  the converse. No normal-form hypothesis was used.
* C149. Applied alone fails inheritance on the operator
  of h w. Adding h fixes this and does not admit d h
  for any d. Rigidity of d is needed for persistence
  under reduction. The unused high part of the first
  environment can repeat h h, which is rigid and blocked.
  Smaller scope is tested for both unfilled terms by C102.
  η never transfers the final equality. Leftover binders
  are removed by joining with a lambda, opening the body
  one index deeper, and reabstracting.
* C150. Every vᵢ is applied. Only calls at the designated
  arguments have a first argument with an internal bound
  head. Rechecked the bare inserted guard receiving a
  spare r and the copies of nested detectors. The revised
  choice t (dᵢ u) zᵢ gives an arbitrary payload, shared per
  guard. The initial dᵢ (t u zᵢ) did not. With these
  readings the all-active calculation compares independent
  slots up to βη. The separate mixed one compares a specific
  filling by β. Excess arguments and the partial applications
  are both necessary for the context criterion. The example
  has exactly the given outer prefix. At a closed last
  reading only the forward implication uses the inner test.
  C142 is consistent with this strengthened result.

## Checks

Lean 4.33.1 with one thread. The aggregate build and
`lake env lean AxiomAudit.lean` in formal retained all
2,849 previous entries and their exact dependencies,
adding 37. From the checkout root
`python3 scripts/check_formal.py` passed on 2,886
declarations in 283 modules, including fresh kernel
replay. `python3 scripts/standalone.py --check` passed
with fresh replay. No extra axioms or proof holes.
The syntax calculation and specialization in C150
are ordinary proofs.

| Source | SHA-256 |
|---|---|
| [PointContextStep](../formal/FrontierResearch/Hierarchy/PointContextStep.lean) | `f953eaa35c882486633c781f9a1250cc6d149574cd27f18d7df52e52b5e831db` |
| [PointContextProof](../formal/FrontierResearch/Hierarchy/PointContextProof.lean) | `f3b564fee20caf6706e2eabf9beecad23c3351d1e23d7a08056615911490fd69` |
| [PointAppliedName](../formal/FrontierResearch/Hierarchy/PointAppliedName.lean) | `4c31aff2eb97ac278ea6b2f15d1a93dd5f6b842d5501f29f886bff26bd236a51` |
| [PointContextGuard](../formal/FrontierResearch/Hierarchy/PointContextGuard.lean) | `fbe6c611972fe182a3becc1b25db42e29531bf62ac8f0b38df1a29ff894da647` |
| [PointContextErase](../formal/FrontierResearch/Hierarchy/PointContextErase.lean) | `2f9ad297c3d14a4be0675bf6243c8a822e7e42a70eded291380244fc535d72d0` |
| [C148](../research/claims/C148.md) | `18994c983fb9869f7f225a02ee55d654e8a560591d8ff4fbce4cc91ab9470d12` |
| [C149](../research/claims/C149.md) | `c9e6f35ea17e3e0f3d798db898c29499e1ee09c7820181d4cfee76b33e40f47e` |
| [C150](../research/claims/C150.md) | `848af5ad55e2cfb7eee5cf450923dbfc6639498f109bd978acb7502c37fc41f2` |
