# Separating selected applications of a variable

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · planning base `2def406231857567aec8a9ef084eca52f99e513c`

## Target and route

[Q008](../research/questions/Q008.md) asks about sufficiency of
the [normal-context rule](../research/claims/C080.md). Two independent
arguments suggest the following equivalent closure rule. It could
simplify the construction of a closed row separating a disequality
while preserving an equation under binders. Check the rule first.
Its proof needs an explicit traversal of β-normal syntax and a
reading preserved by arbitrary reductions. The converse has to
allow k as an argument inside another call of the same variable.

Let t = λx₁…xₙ.j t₁ … tᵣ be a normal argument. Call it selected
when j is one of these xᵢ. A local name bound just outside t is
unselected. In a normal term in a,z and possibly further variables,
transform all occurrences of the free variable z. Recurse under
abstractions and on children of maximal variable spines. Write T'
for the result. For fresh u,w the rules at z are

    z                  ↦ ηu
    z t t₁ … tᵣ        ↦ w t' t₁' … tᵣ'    for t selected
    z t t₁ … tᵣ        ↦ u t' t₁' … tᵣ'    otherwise.

The proposed equivalent condition at closed X is

    L(X,z) =β R(X,z)    implies    L'(X,u,w) =β R'(X,u,w).

The occurrence of z as a bare variable must acquire the η. The
proposed rule does not permit independent changes to all the uses
in the last line.

## First argument to audit

Choose d larger than the sizes of L,R. Write D = λx₁…x₂d.I, using
powers for repeated arguments. Use fresh v,h and define

    R(t) = t D^d I^(2d)
    P(t) = R(t) h I                  Q = λt.v t (P(t)).

Insert Q for z before filling a. Perform the following computation
symbolically. Replace h I when reached by a placeholder p. Its
occurrences will be the whole second argument of a call v M p.
Every other v call is v M N where N can be read recursively.
Neither a bare v nor a bare p has a reading.

Traverse a normal subtree with some surrounding variables assigned D.
At an assigned head with j children discard those children, keeping
the constant abstraction with 2d−j remaining binders before I.
At an ordinary unassigned head recurse on the children. Enter
abstractions with fresh names. A bare z gives Q. For z t … use
v applied to the recursive result for t, the computed P(t), then
the recursive results for the rest. Compute P(t) as follows.

1. Assign D to the n leading binders of t, leaving the stack
   D^(d−n) I^(2d) h I. If its head is now assigned, the j original
   arguments together with d−n spare D's take at most 2d places.
   The identities fill all vacancies and the remainder reduce to I.
   Use p as the output, representing the resulting h I.
2. If it is unassigned, translate the body with the extended
   assignment. An ordinary variable or a z with at least one argument
   gives a neutral term. Append the remaining stack literally. If
   the head is z with no children, the first spare D turns Q D
   into v D p. Append the rest of the stack to that neutral term.

All calls on original syntax decrease its size, with the calculation
for a bare z in the second clause done directly. This yields a normal
expression with h as data. Its instance at p=h I is β-convertible
to the original after inserting Q. The distinction between assigned
and unassigned external names affects only the calculation inside
a second argument of v that will be discarded. Outside those fields
the second argument is p exactly for selected t.

Assume the original identity. After abstracting extra free variables,
apply C080 with h=ηq and p=q I, then pass to h=ηq and p=s with q,s
independent. Read v M s as w applied to the reading of M. Read
v M N for readable N as u applied to the reading of M. A bare s
has no reading. Use ordinary variables except v,s, abstractions and
applications as the remaining clauses. The special calling head always has
at least two arguments. Hence the grammar is unambiguous. Substitution of
readable terms for local variables and arbitrary reduction preserve
readability. A step in a discarded N gives an idle step on the
reading. In particular N cannot reduce to bare s. Apply this to the
common reduct. A bare Q reads as ηu and all remaining calls give
precisely the desired transformation.

## Independent variant

Replace P(t) by z₀ (R(t)) (R(t) h (R(t))) with another fresh z₀.
The selected field is z₀ I p. Other fields have the form
z₀ A (A h A) with A neutral before instantiation. At h=ηq,p=s they
are disjoint modulo β by cancellation at z₀ and q I ≠β s. Read
v M with a field of the first kind using w, otherwise using u for
the second kind, ignoring the field. This uses the method of C076.
Substituting locally into A preserves the field condition.

## Converse, possible strengthening and risks

Given a passive equation apply the proposed rule to its instances
at k=ηz and p=z I. The z y inside ηz is unselected, and z I is
selected. Substitution of λx.w₀ for w then gives C080. The same
route handles active occurrences of k with a first argument still
unselected after these replacements, provided the introduced head
redexes are contracted. One proposal separates the selected calls
further by their leading lambda count, selected index and spine
length. These three quantities are preserved by reduction and by
substitution of outer names.

This note records proof sketches pending detailed checking. Neither
direction by itself supplies a closed realization of a positive
identity under arbitrary binders. Check preservation of readings
by contraction with duplication, weakening and deletion, the
syntactic stack bounds and the cases of nested uses first.

## A test of the rule on delayed evaluations

Use Δ = λd.d d. A proposal for concealing an evaluation from
C080 replaces k I by k x at a bound variable x, and adds the
field x Δ Δ. Upon specializing x to I, the new field diverges
and the substituted expression need not be normalizable.
An attempted condition on a normal equation E was

    E(X,x,x Δ Δ,k,k x)    for fresh x,k.

If the rule above holds, abstract k, take z = x and suppose the
fields x and x Δ Δ and k are used as data. The occurrence x Δ
is selected. Thus E(X,ηu,w Δ Δ,k,k (ηu)) holds. Set u to I and
w to any constant two-place operation, obtaining E(X,I,y,k,k I)
at arbitrary y. Hold y fresh and apply the rule
again to obtain E(X,I,y,ηq,s I). Set s = λd.p and only then
specialize y to the divergent field. This leaves an abstraction
in the k slot. This argument needs the
appropriate restrictions on uses of k and the field k x. They
are both taken as data in this example.

A different attempt was to recognize the test when x is neutral
or I and use an automatic exception for other head normal forms.
There is an additional difficulty with x = λz.b z (z I) at
fresh b. Its own head is external. Nevertheless for k = λr.r h
the field k x exposes h I in b h (h I), and its field x Δ Δ
is β-normalizable. Simple head counts cannot rule out this
combination. These observations motivate a full check of the
syntax rule, especially the case of locally bound parameters
and arbitrary uses of the other fields.

## Implementation route

At the two fresh names v,p use a reading with ordinary names
above and below them. A call v M p is read with its second head
and v M N with a readable second field is read with its first
head. The output also reads M recursively. Neither v nor p alone
has a reading. Check this invariant through contraction. Construct
a normal template simultaneously with its stack calculation,
keeping the interpretation only on branches without assignments
of the large dummy D. After C080 the two special names alone
need a nonstandard reading. Check the converse separately.

## Result

At implementation base `b8190405af31106632b1b263b23351a7c982dba6`
the first argument above gives the [checked equivalence](../research/claims/C085.md).
The independent variant was unnecessary and remains a sketch.
See the [review](../reviews/point-splitting.md). Next test
analogous separation at z y when y is a second free variable.
