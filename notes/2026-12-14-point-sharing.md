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
