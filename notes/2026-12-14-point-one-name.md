# 14 December 2026 · A fixed test with just one name

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md)

## Goal and route

Test [the fixed equation idea](2026-12-14-point-overlap.md#one-variable-and-fixed-equality).
The informative case must remain accessible at arity
one. Force any closed N by taking B=λx.x N. Test
an arbitrary equation on all such N, via C074
and a delayed program. Use C119 for the ordinary
computability step. No appeal to recognizability
of Böhm trees or to a normal form of the supplied N.

For the uniform Lean construction use the one extra
field b a₁…a_n in the argument after Δ, even when
n=0. Set

    r=b (λw.Δ) Δ (b a₁…a_n)        d=b r
    k=b (λu v.d)
    m=b (λw.delay H) I (b I) d     k′=b (λu v.d (m v))
    H=λx s t.C(U x,V x,s,ηs,t).

At rigid d, if either k or k′ exposes a lambda,
use Probe.changes to exhibit a variable spine of
the body of b, itself necessarily rigid. At a
head other than the first binder no handler can
expose a lambda. Check zero arguments, one and
two or more at the first variable. The last case
consumes both binders and exposes the rigid d.
At exactly one, m=H (b I) d. This reduces each
relevant comparison at the same closed row to a
β test. Exhibit the row realizing an arbitrary
closed test argument. Verify the clean inclusion,
fixed equality and common-left versions at the
actual encoded equations, count internal and whole
η-redexes, check exact maximal arities and all
prefix variables. Use C095 for the lower limit at
fixed equality. Keep the unary recovery statement
and the individual complexity question separate.

Read back the new Lean declarations, dependencies
and both directions of each implication. Check the
ordinary enumeration step and sharpness independently.
Replay the aggregate and flattened library, then
the project checks. Compare any alternative proof
using a numeral selector to the all-terms version.

## Checks and extension

I used the full template theorem of [C119](../research/claims/C119.md)
rather than introducing a second numeral recognizer.
The program on a pair [Z,N] evaluates the first i+1
searches in reverse order, making each successful I
release the remaining computation. It compares N to
the ith closed term under the same rigid head. This
also checks that all the programs disagree at a
fresh variable, including at total indices. The
finite avoidance step uses the Scott numerals.
The alternative second reading uses the pointwise
numeral test from C064 as a filter on N, which would
introduce another conjunct in the fixed premise.

Check one further consequence of disagreement at a
free name. At arity at least two take a prescribed
closed X with head normal form and change b everywhere
to an application with head a, the original first
name. Give the selected head variable as many vacuous
binders as there are arguments on its spine, then the
handler λx.x y at the last free name y. Supply I for
the remaining head variables. After assigning X this
is precisely the open challenge. Changing y gives
all closed challenges. Check the η counts and compare
with the simultaneous finite list method of C051.

For novelty I checked the earlier [sources](../sources/README.md)
and searched for equations between deeds, solution
sets and the omega rule on closed arguments. The
[Intrigila–Statman result](https://lmcs.episciences.org/1147/)
concerns adding the omega rule. Here the only equality
is β and we ask about a single quantifier over closed
arguments. No matching fixed-premise result emerged
in the limited search. No priority claim.
