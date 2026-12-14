# A positive equation with a common head and unequal numbers of arguments

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `87693926e8dad8aae87bf1eabde5deb58ded1b41`

## Target and limits to check

For a fixed closed X, any finite list of tails and any β-normal
arguments, consider the equation on bodies

    a P₁ … Pₖ = a Q₁ … Qₖ C₁ … Cᵣ.

Assume it holds at X with tails free and that X exposes at
least k lambdas up to β. Seek a single closed assignment satisfying
the positive equation and reflecting every other normal equality
to X with the tails free. In particular test k=0, r=0, and calls
to a inside the two lists and C. Do not infer the order hypothesis
from the positive equation. The restriction matters when k is
greater than the actual number of lambdas. For X with a head
normal form, [C051](../research/claims/C051.md) still rules out
individual recovery.

## Approach

The [earlier idea](2026-12-14-point-alternatives.md) proposed a
merger and a second recursive transition with an artificial inverse
on semantic values. That inverse would need to remain coherent on
substitution. A different approach suggested in an independent
investigation records the extra applications literally.

Use one protected command F(v,z) and a final command G(v), both
with access to the same dispatcher and the tail tags. Use tagged
cells J(v,z). Work with three operations E,L,R on vertices and a
fixed list C. Consider these transitions

    F(v,z) → F(L(v),J(v,z)) C₁ … Cᵣ
    G(v)   → J(R(v),G(R(v))).

Take H(t) = F(E(t), G(E(t))). If L(E(p)) =β E(q) and
R(E(q)) =β E(p), then H(p) =β H(q) C₁ … Cᵣ by an overlap.
Allow the terms inside the operations and C to refer to H
itself. Use actual β transitions in the pure calculus.

At the level of readings let the meaning of H(t) be Y t.
A sufficient soundness check for a change of centre should be

    L(R(E(t))) =β E(t)  implies  there is a u with
    R(E(t)) =β E(u)  and  Y u =β Y t C₁ … Cᵣ.

Require E injective up to β. Both requirements concern arbitrary
open terms. Here the operation symbols and C on the semantic
side use the meanings of the commands and the free tail names.
All external names shift with binder depth. Test the typing of
every transition at general v as in [C088](../research/claims/C088.md).

## A common reduct

Record the list beginning at the F argument and ending just
before G. A possible centre in position j has value E(t).
To its left the earlier vertices are images by L of their right
neighbours. To the right each vertex is the R image of its
predecessor. The final G repeats the last value. A left expansion
adds one vertex at the front, a right expansion adds one at
the end.

Charge j copies of the list C as arguments pending immediately
after F before the value Y t is available. Treat extra applications
by the ordinary application rule. Two readings can differ in
which part of the spine they use. Require agreement on all common
continuations of their pending lists. With two different centres
the shared vertices between them agree by induction on the
arguments. The condition above moves one centre one step toward
the other, paying for one extra block of applications. No
deterministic choice of an inverse is needed. Empty C must allow
arbitrarily many such moves as well.

Check substitution of readable terms for local variables, the
disjointness of ordinary and partial command syntax, and the
restoration of every typed term and tape after a parallel step.
Complete openings with zero-cost steps as in C088. In particular
a reduction inside a tape can increase its length, so mere
componentwise preservation is insufficient.

## Common head

Set E(t)=t and make L,R constant with respective values q,p.
Take p and q to be Church tuples of the two lists of length k.
Take Y = λt.t X. Replacing a by λu₁…uₖ.H([u₁,…,uₖ]) gives the
actual row. Its meaning at Y is the k-fold expansion of X, equal
to X by hypothesis. This step should work at k=0 with the empty
tuple I. Use simultaneous substitution on the original normal
syntax, including the arguments of the equation. Derive actual
inclusion transfer using the decoder and the raw code equivalence.
For k>0 and a rigid X, the separate two-row argument already
suffices for inclusion. Remaining cases include positive equations
requiring several comparisons after cancelling a common rigid
head or involving local names on the two sides.

## Outcome and comparison with other questions

[C092](../research/claims/C092.md) handles arbitrary substitutions
including open ones, allowing the common head to be any prefix
variable. [C093](../research/claims/C093.md) isolates the part
of encoded inclusion missed by this construction. Its single
deed inspects the actual encoded equations. The exposure
hypothesis is used only to justify a β-equality after taking k
arguments at the chosen head. For an open X replace Y under k
binders by its k-fold weakening.

[Sem](../formal/FrontierResearch/Hierarchy/PointCut.lean#L17)
checks the proposed semantic conditions with open parameters.
[Valid](../formal/FrontierResearch/Hierarchy/PointPath.lean#L18)
checks the two command bodies and the suffix in the typed
interpretation. The shift at each binder preserves parameters.
Right extensions are allowed in the recovery of a tape. No
uniform upper bound on the length of a history appears in
these proofs.

The single assignment witnesses an intersection of equality
theories on normal syntax. This differs from solving a syntactic
unification problem such as the self-reduction question in
[Manzonetto and Polonsky](https://www.irif.fr/~gmanzone/papers/unilc.pdf).
It also differs from the representation of partitions on
closed terms in [C070](../research/claims/C070.md). A limited
search did not identify an equivalent statement. There is no
priority claim.

The next question for this method is whether there is a
decidable test at or above k by treating each curried head as
a formal constructor and quotienting by one ground equation.
Take care to separate occurrence of a prefix variable from
occurrence of a local index under an abstraction. Even an
exact decidable test here would leave the low orders in C093.
A separate approach is still needed to handle arbitrary
systems after cancellation at those orders.
