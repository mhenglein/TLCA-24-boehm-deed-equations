# 14 December 2026 · Recognition by a continuation argument

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md) · base `2cfe64e8d766e9314340b6bc7261dde519009bab`

## Problem

A neutral pattern can be an argument of the
[switch](../research/claims/C120.md). A passive
pattern with a leading lambda can expose its
parameters by projection. What if the same parameter
is used at the head and also supplied to a bound
variable as data? For example ask for the identity

    X (λz.y (z y)) I = X (λz.y (z y)) L

at free y. Does a closed reader reflect every normal
comparison to all solutions of the stated order?
A solution would support the positive direction of
[Q008](../research/questions/Q008.md) for a class
outside both earlier constructions.

## Initial proposal

An independent approach for P(y)=λz.y(z y) extracts
F(t)=λa.t(λw.a). At a true instance F(t) equals
ηy, possibly different from y. Test t=λz.t(ηz)
and λz.t(λw.z(ηw))=λz.F(t)(z F(t)).
Compare residuals of the prefixes z(ηw) to z F(t).
If F has a rigid η-preimage, the right side reduces
to an application of a rigid head to z F(t).
Otherwise every surviving payload should be F(t).
This approach needs a further argument about recovering
the residuals. Generalizing to several z's may produce
inconsistent choices of η-preimage if the head consumes
some but not all of its arguments. Do not assume
that any literal η-preimage is available uniformly.

## A direct test to check instead

Annotate every continuation use. For P(y) above,
besides t=λz.t(ηz), impose

    λq.t (λu.q u (P(u))) = λq.t (λu.q u t).

This holds at P(y) by substitution. In a join, if
a q survives, comparing its two payloads supplies
an actual preimage. If no q survives, projecting
away the annotation makes t independent of its
argument. Every constant abstraction has a preimage.
Test the following generalization.

1. Use several continuations zᵢ. All occurrences
   start with zᵢ y, or more generally arguments
   admitting a left inverse returning all parameters.
   Prove an exact image test on arbitrary terms,
   including divergent ones. If no continuation
   survives need that all terms independent of the
   continuations are in the image, or some other
   test on the residual pattern obtained by replacing
   the continuation occurrences by fresh parameters.
   Compare against the existence of a generalized
   inverse t ↦ y with P(y)=t for every t in the image.
2. In the reader it is enough to find a **display**
   preimage when the test passes at a display.
   Look for a literal occurrence with its payload.
   When a partial call survives, first apply fresh
   arguments to the missing positions. A local binder
   in the payload is allowed during this comparison,
   provided the witness equality holds there.
   Check what needs normalization on displays and
   what follows by induction on the first displayed
   input, even when this new argument is larger.
3. Test the switch law and its encoding with a
   positive system of these patterns against every
   negative normal comparison. Include exact arity,
   internal η-redexes, raw and normalized equations
   and the order of solutions. Check finite witnesses
   and the syntax algorithm independently.
4. Independently, isolate x in a normal equation
   T(X,x) with all occurrences in p x by using a
   long C=λ^N.I as a closed instance. Test the calls
   p u with an extra field v (u r^N). Only the
   chosen C should make a selected v I. The other
   uses of p need not be passive. Explore the case
   of several different pᵢ. A mixed instance with
   independent active calls and unchanged passive
   pⱼ C does not immediately satisfy C140, because C
   can activate when substituting into an auxiliary
   equation. Keep this problem distinct from the
   membership test.

## Full and partial parameter lists

A marked prefix can test more than the condition of
being the whole tuple. At one continuation use
zᵢ Yᵢ with Yᵢ a fixed nonempty list of parameters,
possibly only a subset, compare the two annotations

    λu.q u R(u)         λu.q u S(u)

where u stands for as many arguments as Yᵢ. Compare
the whole terms using these continuations, leaving
others free. If zᵢ is essential in the tested term,
a q has to survive, by projecting away the annotation.
Its arguments should yield one witness to R(u)=S(u).
This permits nesting tests for different continuations.
Avoid assuming one witness can be chosen uniformly
for separate equations.

Consider the tuples

    Pₗ(y)=λz₁…z_k.yₕ (z₁ Y₁) … (z_k Y_k).

Here k, h and the lists vary with l. Parameters are
shared arbitrarily **across and within** components.
Allow k=0. For each term tₗ form

    Fₗ(t)=λw₁…w_k.tₗ (λ^d₁.w₁) … (λ^d_k.w_k)

where dᵢ is the length of Yᵢ. At P this is the
k-fold expansion of yₕ. Match these for repeated
heads using a least k. For each subset of positions
(l,i), nest tests as above on exactly its members.
At the innermost stage impose jointly these equations.

* The revealed parameter values agree on overlaps.
* Each revealed head has the prescribed expansions F.
* After turning every missing continuation into a
  constant with a fresh value wᵢ, the resulting tₗ
  equals Fₗ applied to zᵢ and its revealed data at
  visible positions and to wᵢ at missing positions.

Choose the subset of all essential positions in the
converse. Its test should supply all corresponding
payloads. For still hidden heads use F at the minimum
arity. Since missing zᵢ are inessential, substitute
back their actual calls into the wᵢ slots. Check this
on arbitrary t. For displays try the innermost
literal call for each active zᵢ, using ambient bound
names as fresh parameters. The reconstructed P
applies a display only to neutral data, so it can
be normalized symbolically at the row. Transfer
the identity of the old display with this new one.
This extends the one-variable test beyond the special
case proposed for η. Test multiple occurrences of
the same head at different arities.

## Reducing the number of tests

Try only singletons and pairs. At position i with
a revealed list U, demand the open reset identity

    t z = t (z except zᵢ replaced by λ^d.zᵢ U).

Any two lists satisfying it at an essential position
must agree by joining the two presentations. Include
these identities even inside the pair tests. The
unary choices for essential positions should then be
consistent, and the independent resets commute. For
a displayed value obtain the actual lists from the
prefixes in a common reduct, using the invariant
on syntactic support to retain every displayed name.
This should also simplify the algorithm.

## Outcome and checks

[C145](../research/claims/C145.md) proves the
finite equational test and describes every preimage.
The projection in the first proposal is unnecessary.
[C146](../research/claims/C146.md) uses only pairs
and singletons, and recovers displayed payloads by
cancellation on the reset equations. Choose a first
occurrence from the outside. Rebuilding after removing
the surrounding binders tests even the cases where
one argument is used several times or does not occur.
[C147](../research/claims/C147.md) gives the consequence
test. See the [review](../reviews/point-callbacks.md)
for independent readings and executable checks.

These are ordinary proofs. They apply only to the
specified tuples of patterns. Can a continuation
carry a list of **neutral applications** of the
parameters as well as bare parameters? Reset tests
would recover the actual neutral values, while
F supplies only an expansion of the corresponding
head parameter. Thus one would need a procedure
for preserving the identities of a tuple of
neutral patterns at different expansion widths.
The independent multiple-guard question continues
in a separate investigation.
