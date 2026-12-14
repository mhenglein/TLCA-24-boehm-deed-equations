# Following a call under a local binder

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `c76a08fd2b5499abb5727c4e8264e4f13e7111ea`

## Goal and end-to-end route

For the [remaining question](../research/questions/Q008.md)
an open identity may call x on an argument that binds y and
calls x on y. The [tree argument](../research/claims/C086.md)
only treats free names. Try the following implication. Use β
throughout. Let X be closed and satisfy Simple. Use a normal
equation D(a,k,p) with k only as data. Take a normal expression
P(a,k,y,t) with k,y only as data. Write

    M(k) = λy.P(X,k,y,k y).

Suppose D(X,k,k M(k)) holds with k free. Then at least one
of these conclusions should hold, with fresh independent u,v,w.

1. D(X,ηu,w).
2. P(X,ηu,ηv,u (ηv)) = P(X,ηu,ηv,w).

Thus a law that is sensitive to the designated call forces
the inner expression to ignore the result of the application
whenever both inputs are abstractions. Check both hypotheses
under a local binder. This would cover P(a,k,y,t) = a t.
For D saying a k = a p the two conclusions in this instance
both imply X is constant on arguments. A nonconstant recursive
reader with this law would fail recovery.

## Two tests on a single fresh head

Put V=ηv and K=λd.c d (d I) (d V) with c fresh. Insert K in
the open identity at k. In the argument of D use

    c M(K) (P(X,K,I,c I I V)) (P(X,K,V,c V (v I) (v V))).

These are β-conversions. A normal representative uses k,y as
data in P. Calls of v inside V and v V are unselected in
[C085](../research/claims/C085.md). The displayed v I is
selected. After splitting it, substitute a constant function
to change v I there to an arbitrary fresh s. The rest of the
side must keep its assigned meaning, including the other
occurrences of c, v and the lambda on y.

Try a reading of c r l n which treats it as u applied to the
reading of r when n =β r V. If the two fixed fields r=M(K)
and n=P(X,K,V,c V s (v V)) fail this comparison, read this
exceptional triple as w. The terms in the comparison may
contain c itself. Use shifted references past any local binders.
Neither the middle argument l nor the internal structure of
the exceptional triple should require an interpretation.
If this reading is coherent, D gives the first conclusion.

Otherwise compare the two versions of P, with c V s (v V)
and K V respectively as the last argument. Read c r l n again,
this time checking l =β r I and leaving n unchecked. The
exception with r=V, l=s is disjoint since s is fresh. Thus
K reads as ηu, K V as u V, and the other occurrence as w.
Check all free names and substitutivity before interpreting P.
An assignment to v must still be possible in the conclusion.

This is a proposed use of Simple, not an implication in the
opposite direction for recovery. A proof needs to retain only
the syntax restrictions actually used. A broader test might
allow any two fields with substitution-stable calculations.
Check the second application of the reading against the
[rigid exception](../research/claims/C087.md), which precludes
a blanket replacement by arbitrary fresh terms. Seek
independent review and verify the transfer to exact common
input arities and actual deed equations through C080.

## Outcome

[C096](../research/claims/C096.md) checks both tests. A stronger
conclusion suggested in review follows by lifting a reduction
to a term with one fewer free name. P ignores its final argument
even before expanding k and y. The proof is specific to erasure
of a fresh name from an expression. The outer independence
alternative still has the η on k.

For a nonconstant example use

    L = λr t.r r (t (λy.r r (t y)))       X = L L.

Then X k = X (k (λy.X (k y))) by contraction. All binders in
L bind at least one occurrence. The same property is closed
under β-reduction, and no step on such a term can lose a free
variable. Thus X u and X v at distinct free names cannot
join. By C096 the candidate fails Simple and hence fails
individual recovery. This last application to L is ordinary.
It is not a new complexity bound.

A further question is how far this reasoning goes when a
parameter is used as an operator at several depths. One
possible route is to pass separate arguments to test the next
binder at each use. Check whether a second path to the same
selected call can change both the recomputation and the
reference. A positive test for one designated path would
still require a construction of closed separating solutions
for the remaining equations.
