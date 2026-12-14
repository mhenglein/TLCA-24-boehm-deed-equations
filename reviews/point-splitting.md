# Independent reading of the call splitting rule

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `b8190405af31106632b1b263b23351a7c982dba6`

An independent AI review of the four modules and the guard
argument found no gap in [C085](../research/claims/C085.md).
Human review is pending.

| Module | Reviewed SHA-256 |
|---|---|
| [PointFork](../formal/FrontierResearch/Hierarchy/PointFork.lean) | `0a5439e0ee01e4270f8e991bbf0249e764eedf61f64903042ffd16e3228e2c19` |
| [PointReset](../formal/FrontierResearch/Hierarchy/PointReset.lean) | `4e79f0a59c6c1000aedf24e2855c381c80fbb86927572aed14d038904cb4d5e0` |
| [PointRoute](../formal/FrontierResearch/Hierarchy/PointRoute.lean) | `ac3a40a18e637c53cd77f7f55db1eb730b36fadbcd60cd2f402b3b1d1fa252bc` |
| [PointSplit](../formal/FrontierResearch/Hierarchy/PointSplit.lean) | `91cb4907085bf725f8c6e170848df402aed7b6cf75bb45f0d16e32c30a7cc1c6` |

The review checked that the special calling head has at least
two arguments, that no readable field becomes the bare marker,
and that substitution through a β-contraction can erase or
duplicate fields. Substitution of I for the delay tests its
passivity syntactically, before any reduction. Abstracting the
calling head leaves the slot used in Simple. Closedness protects
the original X when exchanging fresh names.

The size bound suffices for the constant and the bare proxy.
The proof distinguishes entering a binder normally from supplying
a dummy argument. Only the latter can cause extra selections
inside discarded fields. In the converse, inserting ηz for a
passive variable preserves normality, including inside the
argument of another call. The z inside ηz is unselected, while
z I is selected.

The guard example is an ordinary corollary. In the second test
keep the fresh y variable until after using the constant
function. The fourth slot retains ηq. There is no universal
claim at bare rigid arguments. This correction and the scope
of the calling-head restriction are reflected in the note
and the claim.

Lean 4.33.1 passed both modular and standalone fresh kernel
replay. The audit covers 1,865 declarations across 168 modules.
Each of the previous 1,800 retained its axiom dependency set.
