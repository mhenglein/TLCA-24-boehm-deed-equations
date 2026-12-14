# A finite group of comparisons after erasing a parameter

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `ff0a7a858fd611e779f0096c49e7efd00c302888`

## End-to-end target

For P(y) = λx.x y, take the class of closed solutions X
of X P(y) = X P(I) with y free, under β alone.
[C101](../research/claims/C101.md) shows that finitely
many members cannot test all common normal consequences.
Fix a **finite input list** instead. Seek a single solution
and a closed tuple testing every comparison in the list.
Derive a decision rule for the common comparisons.
Apply the result at exact common arities with the marker
decoder. Probe membership must concern actual normalized
or raw code equations. Do not assume arbitrary solutions
of b-headed equations force an inner law when b is
assigned a lambda.

## Proposed route

Parse normal syntax by C082 with saturated occurrences
of a as unary nodes. The value of a node under the
constructed reader A is a rigid J applied to its payload.
Treat each node as opaque in inspecting the ordinary
application tree, so trial arguments cannot open its
head. The candidate X is an abstraction up to β because
P(y) differs from P(I). Use this when parsing bare a.

Call a node argument special if, ignoring the contents
of nodes, it has shape

    λx z₂ … zᵣ.x M V₂ … Vᵣ

where r≥1 and each Vᵢ is any finite η-expansion of the
corresponding zᵢ. M is unrestricted. A comparison
of nodes on special arguments of the same shape, including
the same literal Vᵢ, should be true at every X in the
class. Lift a reduction erasing y in X P(y) through the
finite expansions of x y. A redex whose operator has
been expanded can first consume the argument, giving
the underlying application at an expanded argument.
Then fill the occurrence of y with M, even depending on
these local binders. Arbitrary inserted terms can follow
the same erasing reduction, including copying, since
the old variable itself was never a redex.

For each remaining argument t construct a list of closed
terms C such that P(y) C reduces to λd.I while N(t) C
is rigid in the constructed interpretation N. Try the
following form of Böhm's separation argument, avoiding
inspection of the first argument of the root. Compare
the head and number of arguments after supplying all
leading binders of the two trees. Use wide tuple
constructors labelled by binder identity. When a head
differs or the arities disagree, select different outputs.
When both agree, select a child with a mismatch on the
path down a later argument. A node, a free or an
ambient local head is already rigid. Verify termination
and what happens at η-expansions of any depth.

Combine the tests in one tuple payload

    λz.t (λd.z),       t C,       (t C) t      for each C.

Use A t = J(payload(t)) with J=Ω I. At P(y) all tests
are independent of y. At a collision of two nodes,
if either child is nonspecial, equality of the middle
fields transfers rigidity, and equality of the last
fields gives equality of the children. Descend at that
pair. When both are special the first field records
the arity and all the Vᵢ. Ordinary cancellation and
the special erasure argument should finish the reflection.
This can give a structural decision rule, since the needed
lists C depend only on finitely many parsed subterms.
Seek independent review of erasure, separating tests,
typing assumptions and the scope of the decision rule.

## A stronger target

Let P = λx₁…x_k.x_i M₁…M_m where k,m≥1 and 1≤i≤k.
At each position in a nonempty set W take a neutral
y-headed argument with y free. The remaining fields are
fixed normal expressions on the displayed binders except
x_i. Let w be the greatest wildcard position. The only
free name of P is y. Test the single erasure equation
X P(y)=X P(I). Replacing all the wildcard fields by
arbitrary data, including the local variables, should
preserve the value by erasing the original marked spines.

A form t is aligned if, on padding the shorter leading
prefix of P,t to the longer by η-expansion, the heads
and argument counts agree and each nonwildcard field
agrees up to βη. Read any node as opaque. This use
of η is only on finite trees. An aligned fixed field
contains no nodes or outer names and does not use x_i.
Up to α give the binders in both presentations the same
names. Let r be the leading length of t, so it has l =
m+r−k arguments when aligned, and i≤r. The same Böhm
test works on all unaligned forms. Try the extra field

    h(t) = λx₁…x_(i−1).t x₁ … x_(i−1) E
    E = λu₁…u_w.Ω (u_j for all j≤w outside W).

It erases the wildcard fields on P and records all the
fixed fields literally on aligned t, after padding a
short t to length max(i,k−m+w). Pay attention to
t already longer than k. Fixed data coming from new
arguments must remain syntactic, and applications to E
must leave the fixed fields unaffected. Arity conflicts
inside η-expansions are part of the separation test.

Two points about erasure require proofs. First, replacing
the context of erased variables by a βη-convertible one
retains existence of a reduct omitting the variables.
One can lift β through expansion and project β through
η-contraction for this purpose. This does not compare
the values of two different fixed fields. Second, in
the case l<w, equality of the extra fields compares
each t only **after** padding to w arguments. The last
of the inserted arguments replaces an erased position.
We need the following separate lemma for equality.

## A final marked argument

For d≥1, fresh v, take a context C and subterm U
possibly using local binders of C. Put

    B(v) = λz₁…z_d.U z₁ … z_(d−1) (v z_d).

If C[B(v)] has a reduct without v then C[U] =β C[B(I)].
Here I is identity, and there is no η-rule.
Try two inductive judgements, with v an external name.

* Read(V,R) uses ordinary variable, lambda and application,
  with v read as I. Also read λz.T as R if T reads as
  R z and Pending(T,R), using fresh z for R.
* Pending(V,R) holds if R exposes a lambda. It also
  holds at V=P (v T) when Read(P,R) and T has a reading.
  Propagate pending evidence from a body through a
  binder fresh for R and from Pending(V,R S) to
  Pending(V,R). Allow β-conversion on the reading.

Both judgements should be closed under local substitution
of related terms and under β reduction of the source.
For the critical redex at P (v T), a literal lambda P
either reads as an abstraction, or its marked reading
supplies Pending on the body, preserved on substituting
v T. If the source omits v, Pending forces R to expose
a lambda, and Read gives equality by β alone. Build the
mark from the innermost binder, projecting pending
evidence to shorter prefixes. This proof is intended
for formal verification before using the lemma.

## Erasure and βη

Use a relation E(p,q) for identical names, applications,
lambdas and E(p,q) ⇒ E(p,λx.q x). Keep β as the actual
equality for erasure. Simulate a parallel β step in
either term by a conversion in the other, retaining E.
On a shorter redex, all expansions of its operator
normalize up to β to a lambda with expanded body.
Conversely projecting the contraction of an expanded
operator merely cancels that expansion. Finally a step
inside λx.q x producing a contraction at its body requires
q itself to be a lambda, so the result is a reduct of q.
This should imply that β-convertibility to some term
in a smaller scope is invariant under arbitrary βη,
by compatibility with contexts. Also formalize replacing
a wildcard head by arbitrary local fillings, including
when that head has arguments. Together these supply
the semantic steps for the common-consequence test.

## Simultaneous erasure

Try a finite family of patterns with the same leading
binders, head and number of arguments. Suppose each
position varies in at least one of the erasure laws.
The other fields in the law may be different for every
test. Is erasure then forced at the pattern with *all*
positions varying independently? This would explain
why parallel attempts to combine separating tests for
different wildcard positions may fail.

Write M for the term with independent fresh names in
all positions. More generally take any open term with
d external names beyond a local scope n. Assume, for
each i<d, that replacing the other names by arbitrary
expressions, possibly different at different occurrences
and depending on local binders, can make the whole term
β-convertible to one in scope n. Use a relation permitting
replacement of any packet with leftmost head j outside
the scope, provided j is in an allowed set. It includes
spines and surrounding lambdas. Project a parallel step
back from the filled term by the mask construction in
ProbeLimits. A new redex caused by a filling lies inside
a packet or extends a packet by an argument. Hence one
obtains a reduct of M where each i is missing or hidden
under some other external head. This property should
persist through every further reduction by Fill.step.
Intersect over all i by confluence. The first surviving
external name cannot be hidden this way. The single
common reduct therefore omits all d names, so even
locally dependent fillings agree. Check this argument
in Lean and seek an independent falsification.

## Does the erasure restriction simplify the full problem?

Given any finite list of patterns with bound heads and
arbitrary fields, try the map

    E(a) = λ^m.a I
    Z(a) = λt.a (t E(a)^k)
    W(a) = λu.a (λ^k.u).

Use k,m large enough to erase the fields on the list.
Test whether substitution into arbitrary normal contexts
normalizes effectively and preserves the criterion Simple.
Only bare whole sides could spoil the exact arity.
Check C095 on loss witnesses. Check W(Z(X))=ηX and
what happens for rigid X. Aim for both directions of
a uniform reduction, also on the full sequence of C101.
The test asks for recovery at a candidate satisfying
these laws, as distinct from deciding consequences of
the laws alone.

## Outcome and sources

The first untyped separator works, but the choice of a
small constructor in C088 matters for obtaining a recoverable
solution. Ordinary wide tuple selectors have no such small
typing. Use one rigid cell around a choice of actions for
all stages, storing each raw argument separately under
another cell. In particular a trial with fewer arguments
than expected may never reach the selector. Its final
argument is then recovered in the stored fields under
the remaining lambdas. [C103](../research/claims/C103.md)
gives this construction. The test at the final wildcard
uses the exact head arity, preserving all visible η-choices.
An ordinary η-contraction of a visible trailing argument
would be incorrect, as the example with λx z.x y z shows.

The simultaneous erasure argument recovers the open
perpendicular lines result. See Endrullis and de Vrijer,
[Reduction Under Substitution](https://doi.org/10.1007/978-3-540-70590-1_29)
and the [version of record](https://research.vu.nl/ws/portalfiles/portal/2411004/219628.pdf#page=13),
§6, Lemma 21 and Theorem 22. Their argument analyzes the
visible heads left by substitutions at numbered holes.
The proof in [C102](../research/claims/C102.md) uses
the parallel steps of this project with arbitrary permitted
packet fillings at individual occurrences. The distinction
between the open and closed models is discussed in
[Manzonetto, Chapter 8 summary](https://drops.dagstuhl.de/storage/00lipics/lipics-vol260-fscd2023/LIPIcs.FSCD.2023.3/LIPIcs.FSCD.2023.3.pdf#page=6).
In particular no conclusion is drawn from erasure at
every closed instance. No priority claim is made.

[C104](../research/claims/C104.md) shows the limitation of
restricting the input candidate to solutions of such laws.
Even simultaneous erasure of every displayed example in
C101 still permits a copy of the full problem. Test next
whether a failure requires some expression at X to produce
arbitrarily many *persistent* copies of closed rigid tags.
A restriction on arbitrary computations of X would have
to distinguish the recoverable enumerators of C083.
