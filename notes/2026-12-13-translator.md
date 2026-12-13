# Translating candidates to probes

13 December 2026 · [issue 49](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/49)

## Route

Fix the C034 operator at residual scope n. Compose the decoder with the
table of images of variables including one fresh variable for the candidate.
Abstract that variable to obtain a closed T. Substitute for the variable
in the table reading laws before using preservation. Prove the result for
a single body, then compare two. Test injectivity at the first marker.
Check n=0, non-normalizing candidates, and prefix eta redexes separately.

## Proof

Write m=n+1. Let U be the closed operator of C034 at scope n,
and d the closed decoder for the given markers. For fresh variables
y₂,…,yₘ write e(t) = U (λy₂…yₘ.t). Define

    T = λx z. (d z) e(x) e(y₂) … e(yₘ).

Here x remains free in e(x) until the outer binder captures it, and
each e(yᵢ) binds its own variables. Thus T is closed. For closed X,
(T X)c₁ =β e(X), and (T X)cᵢ =β e(yᵢ) for later markers. In particular
T X =β T Y forces e(X) =β e(Y) and hence X =β Y by C034. Congruence
gives the converse.

For F with clean neutral stripped body P, put Pₓ=P[X,y₂,…,yₘ].
Using the reading laws and C034 gives

    D(F)(T X) =β P[e(X),e(y₂),…,e(yₘ)] =β e(Pₓ) =β U (F X).

Both raw and normalized codes satisfy this identity. Comparison with
G and reflection on residual bodies give the exact test. When n=0
there are no later entries and U takes its argument directly. No
step assumes that X reduces to a normal form or that an initial
abstraction of F is eta-free. For open X the argument about scope n
can fail. The separate existential theorem C033 uses a larger scope
and gives a closed probe even then.
