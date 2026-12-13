# A candidate for one uniform probe

13 December 2026 · [issue 37](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/37). Proposed proof.
The construction below is under test. C025 covers only the first tool.

## Claim to test

For fixed m and any substitution σ of the m parameters by possibly open
terms, seek one closed tuple preserving and reflecting beta equality for
**every** beta-normal eta-free neutral body over those parameters. Taking
σ to be the candidate and m−1 distinct fresh variables would settle Q003
positively with one probe. This is the order of quantifiers missing in C015.

## First-order rules

Write A(u) for an atom containing the meaning u under σ, closed by
abstracting a common number of residual variables. Use a syntactically
rigid pair headed by Ω with an atom tag. Write B(h,t) for a different
rigid pair carrying a history h and an argument t. All such data in a
command are opaque to the command. Fix a stream of pairs (aᵢ,bᵢ).
Use one further rigid pairing constructor J. Require only these rules.

    Hᵢ(x)      abbreviates Fᵢ(x,Gᵢ)
    Fᵢ(x,z)  → Fᵢ(aᵢ,J(Hᵢ₊₁(x),z))
    Gᵢ       → J(Hᵢ₊₁(bᵢ),Gᵢ)
    W(h)     → λv.W(H₀(B(h,v)))

Weaken h when going below v. These first two rules are a variant of the
[Statman–Barendregt construction, pp. 570–572](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6BCD6ACD4331B7DA55CC1987D99A49DB/S0956796899003548a.pdf/div-class-title-applications-of-plotkin-terms-partitions-and-morphisms-for-closed-terms-div.pdf#page=6).
They give H₀(aᵢ) =β H₀(bᵢ) by opening the preceding i levels in both,
then one F step on one side and one G step on the other. In particular
there is no need to decide beta equality, implement a comparison or
assume that a self-referential family is already a partition.

## The possible resolution of the circularity

Realize **each** F, G and W by a saturated command headed by D D from
C025 and distinct closed normal tags, followed by passive arguments.
Opening that head in one parallel step allows a path of free steps to
the indicated right side. No free step can open a command.
Use a common closed program for dispatch. All its data management must
reduce for free. To implement an administrative redex, the following
binding form and its call have only free steps, even under substitution.

    λx k.k T          applied to U and then I

Raw lambda terms in an atom need no evaluation at all. The crucial
requirement on the stream generator is a path of free steps at each
closed numeral to both **canonical** arguments. Every state occurrence
it emits uses the same protected D D.

Define a grammar of canonical trees with values as below. Show that a
single unrestricted parallel step from any canonical tree can be followed
by free steps to a canonical tree of the same value. Induct on the
canonical tree. At a command, finish the children using their induction
hypotheses and, if D D opened, use the dispatch equation. This only uses
the static typing of each generated pair, never reflection for their
reducts. At W the new binder simply records the fresh variable. There
are no raw applications of a command left in a canonical tree.
Represent an application W(h) t directly by W(H₀(B(h,t))).

Now any reduct of a canonical tree leads by free steps to another
canonical tree of the same value. For induction on the number of original
steps, commute the free completion of step one across the entire remaining
path by C025. The path from the completed tree has the original remaining
length. If two canonical trees are beta equal, take a common reduct, then
their two free completions. Confluence for free steps gives a common
**free** reduct. The grammar must be closed under free steps without
changing values. Thus all that remains for reflection is unique typing of
one literal canonical tree. This argument avoids the invalid induction
on sizes of beta proofs between self-referential samples.

## Values and the grammar

At local depth d, distinguish the d bound variables from label variables.
Use canonical names for beta classes of atom contents, as in Labels.
The value of a template is a syntax tree with those names and local
variables. At an application of a bare label to a template containing no
local, return a label for the semantic application. Otherwise keep the
syntax. When closing a lambda whose body is a shifted operator applied
to the last local, undo the expansion. This is a rule for the *value*
only. It is not an eta conversion in the object language. Opening W in
the rule above preserves its value since the final variable is a local.
Use the occurrence and shape invariants in C021 to check that on an
original eta-free template the special closing rule never fires.
Only variables or applications with local head are kept as literal
applications. An explicit lambda stays a lambda in the representation.

Give A(u) the value of the label for u. Give B(h,t) the application
value described above. F, G and J have weights in the abelian group of
integer-valued functions on syntax. Let [v] denote the indicator of v.
Every emitted pair needs a common value vᵢ at the current depth. Set

    weight(Fᵢ(x,z)) = [value(x)] + weight(z)
    weight(G₀) = 0
    weight(Gᵢ₊₁) = −[vᵢ]
    weight(J(a,b)) = weight(a) + weight(b).

Both rules conserve weight by direct addition. Hence H₀(x) has weight
[value(x)], which uniquely determines the value read by W. Rigid
constructors, tags, and literal command arities must make the decoding
unambiguous. Check weakening for the W rule and freshly bound variables.

## Stream obligation and controls

For each independent neutral call p t in clean syntax, let aᵢ be the
key B(H₀(A(p[σ])), T(t)) and bᵢ be A((p t)[σ]). Here T(t) is the canonical
translation of t at the closed tuple. One option is to use specifically
the normal, eta-free argument patterns of the finite graph with fresh
labels for their independent subterms. The stream need only cover every
required key. It must never emit an invalid one. A generator requires
a lambda representation and a total correctness proof, including for
unused indices. The stream, dispatch, typing, and final transfer are
still open. Failure of any one of these conditions is a failure of this
route, not a lower bound against other probes.
