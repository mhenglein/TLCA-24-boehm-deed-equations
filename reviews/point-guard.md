# Readback of arity transfer and the evaluation test

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [C072](../research/claims/C072.md) · [C073](../research/claims/C073.md)

An independent AI reader reviewed the two modules, proof routes and
claim drafts on base `55d0c60124a8641166476d31d9b9cd905d02ae67`.
The integrator ran the checks separately. Human review remains open.

| Module | Reviewed SHA-256 |
|---|---|
| [PointArity](../formal/FrontierResearch/Hierarchy/PointArity.lean) | `722e5f2162e8b81e75f9f5d96eeaceaff4e9dc076ee2da733912bb2bc1ed1971` |
| [PointGuard](../formal/FrontierResearch/Hierarchy/PointGuard.lean) | `15cda2421c1a5194b1a65e02f022f8d1226bf2e4947253615559235ccfc3a906` |

The reader checked both directions for the open residuals and the
forward transfer for agreement of full encoded sets. The open table
used to reflect equality appears only in the proof. Slot 0 is last.
The source tail may be empty. The first expression may use the last
name, since its residual is equal to a closed term. The proof works
with independent marker lists and simulates a probe by a clean deed
before choosing inputs. The two arity results do not equate Point
with existence of an exact probe. We made the lower arity bound
explicit in the concluding sentence of C072.

For C073 the reader checked the substitution and scope hypotheses,
the biconditional on **all** open terms, the normal delayed terms,
the two applications of the guard at closed arguments and the two
reflections at the candidate. The proof uses the normalized row
theorem. Raw code equivalence follows from `Diagram.codes`. The
example retains k and also admits a direct C052 argument. The
implemented instance and universal hypothesis are identified in the
[updated note](../notes/2026-12-14-point-guards.md). The coupled
terminal and the informal perturbation argument remain outside
the result.

The modular check (1,484 declarations, 143 modules) and standalone
check passed with fresh kernel replay on Lean 4.33.1. All 1,450
pre-existing axiom sets were preserved.
