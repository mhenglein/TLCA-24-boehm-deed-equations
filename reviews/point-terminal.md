# Review of interpolation and the two necessary tests

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `198ffe0680b84d02eb1215ed552e30b7706b18eb`

An independent AI reader checked the five new modules and two
extensions, then the stronger version requiring the law only on
abstractions, the two open tests and the ordinary claims. The
integrator ran the checks separately. Human review remains open.

| Module | Reviewed SHA-256 |
|---|---|
| [PointShift](../formal/FrontierResearch/Hierarchy/PointShift.lean) | `33dbfaa3ed340b64ac4a3ad3749da910e568ff718048d916fb4bd5493b3a04cf` |
| [PointColour](../formal/FrontierResearch/Hierarchy/PointColour.lean) | `269eaadd69ae0800cde42aea4f56e8df5b96c95e02bf212f62619e6daab3d278` |
| [PointPin](../formal/FrontierResearch/Hierarchy/PointPin.lean) | `be4d877820ebed6a729e0fbea7997a7e15601030a0b0c45cf2fef51ba7e93cb4` |
| [PointLift](../formal/FrontierResearch/Hierarchy/PointLift.lean) | `d52739116818fdaeb8328e0db449820f3a5c4ca4c03e986cb9d11a3f468b6613` |
| [PointInterpolate](../formal/FrontierResearch/Hierarchy/PointInterpolate.lean) | `87742020094668d837f9c5a1ffb035a0c7951ab3df7c10cc84548ff4bc91f1d2` |
| [PointExposure](../formal/FrontierResearch/Hierarchy/PointExposure.lean) | `cd2b559a18ba81e21448c0a56776b0940f78c15d464641e24e4ed35aa2caed78` |
| [PointTerminal](../formal/FrontierResearch/Hierarchy/PointTerminal.lean) | `b4851d43ab75c8da532b42905d59debf5fe8eb3c651621fdbe88ec9487271afb` |

## Tying two free names

The marked-head proof shifts the external reference terms above
the marker. It reflects weakening and preserves the indices under
ordinary β-contraction. The substitution at the end uses independent
fresh variables. The earlier [specification](../research/claims/C076.md)
and [counterexample](../research/claims/C077.md) retain their claims.
An initial audit caught removal of two proof projections of the
closed-reference structure. The final source keeps that structure
and the old statements for closed references.

For [C078](../research/claims/C078.md), the reader checked that a
replacement cannot make a lambda available to an outer redex,
that reductions in shifted data lift through renaming and that
a copy of the free marker cannot be hidden inside such data.
In particular the proof covers different numbers of reductions
in different copies, duplication and erasure. The recursion on
the two readings covers each orientation of the exceptional case,
the case of two marked copies and the passage under binders.

## From a change to a failure

[C079](../research/claims/C079.md) abstracts both fresh variables
to get a normal observable. The expression producing the alteration
may be arbitrary. It is delayed before the original arguments are
inserted. The reader checked both alternatives for the changed
side, both guard cases and the lambda-valued last reading. The
four bodies are chosen before the probe. The normalized test uses
the actual assignments, with the last slot numbered 0. The original
test has free residual names. C072 transfers failure to any common
arity ≥ 2. Raw codes give the same probe bits by Diagram.codes.

The first proof used a law for all k. All three uses turned out to
be at literal abstractions. The reader independently verified this
strengthening and the two tests at free names. In the reverse
direction substitution alone suffices. No argument extends the
conclusion to rigid k. The sufficient condition for failure has a
Σ⁰₂ description. Its necessity is unknown.

The final modular check audited 1,657 declarations across 153
modules on Lean 4.33.1. All 1,575 earlier declaration names and
exact dependency sets were preserved. Both modular and standalone
verification passed with fresh kernel replay.
