# 14 December 2026 · A parameter shared between different calls

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md)

## Target and route

Write W(y)=λd.y, U(y,z)=X (W(y)) z and S(t) for
X t I =β X t L. Consider the three open laws

    S(X y y)
    S(X U(y,z) U(y,w))
    S(X (η U(u,z)) U(v,w)).

They permit two calls to share y but vary z and w
independently. Can one also give them independent first
parameters u,v in the second law? If not, can closed
probes still handle **every** further negative at
solutions? These are two separate questions.

1. If U(y,z) is rigid and retains z in every reduct,
   mark the two rigid terms in a join of the second
   law. Try to vary their y's separately. The third
   law covers the case of a lambda reduct. Otherwise
   U must lose its control. This would rule out
   using a uniformly injective data reader of C125
   with only the allowed I,L identification, or a
   uniformly wider reader, against every negative.
2. To recognize both a node and its η-expansion by
   external tests, replace the J layer of C123 by
   G(d)=J (ηd). Prove that the extra application
   permits no unwanted step under the binder and that
   cancellation reflects equality on rigid terms.
   Check the orbit kernel and both return criteria in
   Lean. This check is on pure λ-terms with open data.
3. Use the periodic tests to implement a reader with
   the independent rule, and a second reader erasing
   at precisely the required abstractions on displayed
   arguments. Check that canonicalizing the erased field
   preserves the argument of every marker test, even
   when itself inside another term that can erase.
   Prove recovery separately and look for a negative
   distinguishing the two classes. Return to the actual
   input equations with the closed tags.
4. Try several different numbers of trailing controls
   and seek a general condition on rigid terms sharing
   parameters. Locate the remaining obstruction to
   [Q008](../research/questions/Q008.md). A solution for
   the displayed premises alone does not prove a complexity
   bound on all candidates.

## General rigid arguments

The argument by private occurrences suggests a stronger
intermediate question. For a family of rigid terms Rᵢ
and arbitrary replacements Qᵢ, possibly with lambda
reducts, does it suffice to transfer every equation

    Rᵢ =β C[R]

for arbitrary λ-contexts C? Lift a join through
the rigid substitution on both sides. At each maximal
marked region one side is a reduct of Rᵢ. The other
is an arbitrary filled context. Check the surrounding
binders in this argument and lower the context before
applying the hypothesis. If this works, let S(t)
consist of the names in every reduct of t. Draw an
edge i→j if the displayed equality is possible with
j in S(C). A recolouring of occurrences of each
original name according to packet number should
preserve the whole theory exactly when it is constant
across each such edge for names in S(Rⱼ). Prove the
end-to-end statement in Lean, including necessity
and an exact interpretation of the support after
substitution. This would allow overlapping supports
without any private name at all. The contexts are
untyped and need not be normal.

## Outcome

[C126](../research/claims/C126.md) proves the full
presentation and renaming criteria and characterizes
arbitrary independent substitutions. [C127](../research/claims/C127.md)
derives the dichotomy. The presence of extra fixed
free names overlapping the supplied terms would
invalidate the copy rule. The counterexample added
after review uses this distinction. [C128](../research/claims/C128.md)
proves the modified orbit test and the conditional
quotient calculation. C126–128 have Lean proofs, with
the sharpness illustrations given separately.

The [two-reader result](../research/claims/C129.md)
answers the second question for these three laws.
The first question has a negative answer. In particular
neither a uniformly wider model nor the preceding
control-retaining readers suffice even to distinguish
the last pair of actual equations. The erasing reader
does so. This result is ordinary mathematics.

[Endrullis and de Vrijer](https://joerg.endrullis.de/assets/papers/lambda-reduction-under-substitution-2008.pdf#page=5)
use reduction under substitution for a general
genericity principle involving terms of order zero.
[Selinger](https://www.mathstat.dal.ca/~selinger/papers/combinatory-2up.pdf#page=8)
discusses the distinction between indeterminates
and interpreting free variables by elements. The
specific test here concerns changing an open family
inside every equation and permits arbitrary terms
as the new values. No priority claim is made.

## Checks

Run `python3 -m unittest discover -s tests -p test_point_sharing.py -v`
at the root. Six tests passed on Python 3.13.13.
[Procedure](../experiments/point_sharing.py) ·
[Tests](../tests/test_point_sharing.py).

The procedure also canonicalizes a permitted L control
to I. This does not affect any vacuity test, nor can
it change which node lies in the operator position of
an expansion. The extra choice of representative in
Q adds no successful case in these particular laws.
It could apply only with a periodic first argument
and a control I or L. The former is a node unequal
to either literal and neither literal is a V-node.

* Compare this procedure with direct equality recursion,
  retaining the extra choice of representative, on
  400 switches and 256 comparisons. Use the four leaves
  b,I,L,W(b) and the 16 binary nodes on them. The first
  reference test incorrectly recognized just W(b) as
  vacuous among these leaves. L=W(I) is vacuous too.
  Correcting the reference removed the disagreement.
* Pack all three original laws, both separate conclusions,
  the always-false control and the single η change at
  each exact arity from two to seven. Check vacuity
  after internal erasure, dependence of the operator on
  a surrounding binder, an erased first block, partial
  application and invalid inputs.
* Also cover in C125 a repeated child whose last slot
  must change before it matches, with and without the
  production permitting the change.

There is no randomized input or search limit. These
finite checks cannot certify the ordinary reader proof.

## Remaining question

The proof of C129 uses a particular erasure forced
by the parameter pattern. Can a rigid reader preserve
the relevant presentations on **all** overlapping
arguments of an arbitrary positive equation and still
distinguish a given further negative? First test how
many independent observations can be supported by a
single rigid output.
