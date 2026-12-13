# Closed deed solutions under βη conversion

13 December 2026 · [Issue 62](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/62) · TLCA-24-beta-eta

Claimed on `af0eb4bbb5ee400b3814dbbcf19a7bf14964bc8d`. Rebased for handoff on `5f3685caf0eafdeeb69acc7a7ad3b2d7fcbc46e7`.

**The closed solutions of the deed equation determine the original closed
solutions exactly when the two positive lengths agree.** At equal lengths,
inclusion transfers too. This holds for every closed β-normal input,
including inputs with η redexes. The proof does not assume that candidates
normalize.

At two slots take F = λab.P and G = λab.Q. For any X, test P and Q with
a := X and b := y fresh. Their equality is exactly the original answer at X.
One closed pair can reproduce this answer and the answer for a second
equation at the same time. Its first entry may have to differ from X.
This last detail explains how recovery coexists with ω-incompleteness.

The [Lean module](../formal/FrontierResearch/BetaEta/Variant.lean)
proves the classification and a decision procedure for inclusion of the
encoded sets. Only the separate first-entry example takes Plotkin's pair
as a hypothesis. The [review](../reviews/variants.md), [module guide](../formal/FrontierResearch/BetaEta/Variant.lean.md)
and [checks](../results/README.md#two-variants) distinguish the ordinary
argument, the Lean results and the bounded controls.

## Source and convention

- [Böhm's HTML entry](https://tlca.di.unito.it/opltlca/opltlcasu31.html)
  and [original sheet](https://tlca.di.unito.it/opltlca/problem24.pdf)
  use an unqualified equality sign for the equations. They mention βη
  normality for markers. This does not specify βη for the equations.
- [Barendregt's author Coda, p. 27](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27)
  uses β-normal inputs with a common prefix length and distinguishes the
  original closed candidate from the encoded candidate. The
  [published Koan 6.9, p. 15:25](https://www.cs.ru.nl/~henk/HB.Boehm.pdf#page=25)
  writes β for the encoded equation and omits the other equation in its
  final sentence.
- [OpenTCS](https://www.opentcs.cc/problems/the-equational-meaning-of-deeds/)
  explicitly writes βη twice and marks its listing unverified. Here we
  study that convention as a separate variant. The
  [approved problem](../research/problem.md) and its
  [β classification](../research/claims/C018.md) stand unchanged.

Use pure finite untyped λ terms modulo α, capture-free substitution and
left-associated application. Write ≡ for unrestricted βη conversion, the
least congruence containing β and λz.T z = T when z is absent from the
free variables of T. This includes conversion under λ. There is no ω-rule.
Use I = λx.x, K = λuv.u and J = λuv.v.

Fix ordered lengths m,n ≥ 1. Take two pairs (F,G), (U,W) of closed
β-normal terms with exactly m,n leading lambdas in each pair, respectively.
The default counts the **given** syntax. Stripping every leading lambda
leaves a neutral body, meaning a variable with zero or more arguments.
Internal λ subterms are allowed. Use the first k markers from one sequence
for every side of length k. Write

    Dₖ(F) = λs.F (s c₁) … (s cₖ)                 (s fresh)
    E(F,G) = { closed S | Dₘ(F) S ≡ Dₙ(G) S }
    O(F,G) = { closed X | F X ≡ G X }.

The β-normalized wrapper is a deed by [C002](../research/claims/C002.md).
The raw wrapper has exactly the same answers by congruence. The lengths
and marker sequence are known. The data is the whole set E. Knowing the
two encoded terms themselves is a stronger input.

**Theorem.** For all choices of the two pairs, E(F,G) = E(U,W) implies
O(F,G) = O(U,W) if and only if m = n. The same classification holds for
the implication with ⊆ on both sets. For equal lengths the conclusion
even holds pointwise for open X. For unequal lengths the counterexample
uses η-free inputs and agrees on every open probe too.

## What markers must do

For length k a closed decoder d with d cᵢ =β πᵢ suffices, where
πᵢ = λx₁…xₖ.xᵢ. A closed tuple A is then read by the closed probe

    S_A = λz.d z A₁ … Aₖ.

The same construction with fresh variables works for open tuples.
Every probe S produces its own tuple (S c₁,…,S cₖ). Thus closed E
compares precisely the closed tuples at common length. At unequal lengths
the shorter side uses the corresponding prefix of that tuple.

The [finite separation theorem, Barendregt 4.6, p. 15:18](https://www.cs.ru.nl/~henk/HB.Boehm.pdf#page=18)
takes finitely many **closed** terms with pairwise different βη normal
forms and arbitrary **closed** targets. A single list of closed arguments
gives those targets by β. Use the projections as targets and abstract the
marker to obtain d. [C014](../research/claims/C014.md) gives a local proof
for distinct closed βη normal markers. [C020](../research/claims/C020.md)
also covers the literal positive Church numerals, including one.
For closed β-normal markers this distinction of βη normal forms is
necessary for a decoder, by congruence and distinctness of projections.
Plain syntactic distinctness fails already for I and λab.a b.

This restriction matters for the theorem. For those two colliding markers,
compare λab.a with λab.b and compare λab.a with itself. All encoded
probes pass both equations. At X = I the first original compares λb.I
with I, distinct βη normal forms. This is outside admissibility.

## The generic observation

Let m = n = k, and write P,Q for the two bodies under their common prefix.
Substitute (X,y₂,…,yₖ) for those k variables, choosing all yᵢ fresh and
different. The two resulting terms are equal exactly when F X ≡ G X.
One direction abstracts the yᵢ. The other applies both residuals to those
fresh variables. No property of X is required.

Consequently one generic S_A reads the answer uniformly in the inputs.
For a closed X and k > 1 one can also use a single free variable z.
For i ≥ 2, replace yᵢ by z πᵢ in the table, with z fresh. The reverse
substitution z := λp.p I y₂ … yₖ recovers all fresh values. Abstract z and apply to z
once if a single occurrence is desired. At k = 1 the constant probe λz.X
suffices. Testing one open expression and testing all its closed instances
are different operations.

## Why all closed answers suffice

The proof uses [C015](../research/claims/C015.md) and
[C021](../research/claims/C021.md)–[C022](../research/claims/C022.md)
at the level of their constructions. Their β statements alone do not
supply βη reflection.

**Finite comparison lemma.** Given any finite list of β-normal neutral
bodies over k parameters and any simultaneous assignment a, there is
a tuple b of closed terms such that for every two listed bodies P,Q,

    P[b] ≡ Q[b]    iff    P[a] ≡ Q[a].

The assignment a may have free variables or diverge. Its entries need
not admit any normal form.

1. Contract η bottom up inside each stripped body, leaving the k outer
   binders outside this operation. In a β-normal λz.R z the operator R
   must be neutral. Removing the binder and final argument therefore
   introduces no β redex. A neutral root stays neutral, scope is preserved
   and all instances remain equivalent by substitution. The shortened
   bodies are β-normal and η-free. The rest of the argument uses them.
2. Build the finite application graph of the bodies. A vertex names a
   term in the parameters. Local variables bound inside a body are kept
   literal. In a bottom-up traversal, collapse an application of a bare
   vertex i to a template t independent of surrounding locals into a
   vertex j. Drop the surrounding local scope when recording the edge
   (i,t,j). Keep other applications and abstractions. A kept first
   argument of a vertex must depend on a surrounding local. No local
   occurrence can be lost by a collapse, and only a literal local can
   become that local. Hence a new λz.R z with z absent from R cannot
   appear. The recorded templates remain β-normal and η-free. Every
   top-level neutral body ends at one vertex, since there are no locals
   there. Expanding vertices recovers the original syntax. In any table
   satisfying the edges by β, replay of the traversal gives the value of
   that vertex by β. These are the `Graph.checked`, `rootOriginal` and
   `rootReplay` properties in [CompileGraph](../formal/FrontierResearch/CompileGraph.lean).
3. Interpret each vertex by its term at a. Colour each by the **βη class**
   of that interpretation. A colour can be represented by the number of
   any fixed representative, without deciding equality. If two edges
   have the same source colour and literally identical templates after
   relabelling by colour, their destinations have the same colour.
   Indeed, replace each label by the chosen representative under the
   local binders. By weakening and congruence this preserves equivalence.
   Both applications now agree. The colour table is consistent.
4. Realize that finite table by closed states Rᵢ. For each edge,
   Rᵢ t[R] =β Rⱼ, using colours as labels. The extra point is that
   **different states remain different under βη**. Here is why.
   [Machine.realize](../formal/FrontierResearch/Machine.lean) uses a
   finite classifier per state. It recognizes the argument template
   and calls the destination by self-application. Two extra names serve
   as passive inputs. A template opened on these names presents its
   syntax to the classifier. At an active head whose first argument
   contains a local, the opened argument contains a spare name and
   selects passive behaviour. The induction is on smaller templates,
   independent of the result of any recursive call. A bare state i
   therefore presents the atom i. By
   [Observe.discriminate](../formal/FrontierResearch/Discriminate.lean),
   for i ≠ j there is a closed H with H Rᵢ =β K and H Rⱼ =β J, the two
   binary projections. They are different βη normal forms. If Rᵢ ≡ Rⱼ
   congruence would give K ≡ J. This uses the classifier itself, beyond
   the β-injectivity in the statement of `Machine.realize`.
5. Give each parameter the state of its colour. By replay, equal
   colours give β equality on the shortened instances. Unequal colours
   give βη inequality. Undo the shortening by congruence. This proves
   both directions on the whole list at once.

Apply the lemma to the four bodies at (X,y₂,…,yₖ). If X solves the first
original and fails the second, the single closed tuple gives a closed
probe in the first E and outside the second E. This is the contrapositive
of inclusion. Exchange the pairs for equality. This argument uses a
finite list **before** choosing the closed probe. It needs no stronger
uniformity result from [C033](../research/claims/C033.md)–[C035](../research/claims/C035.md).

### A computable inclusion test

Apply the existing [C023 graph test](../research/claims/C023.md) to
the four shortened bodies. Given any βη assignment making the first
equation true, step 5 gives a closed β assignment on which that equation
is true by β. If the test accepts, the second is true there by β too,
hence true by βη on the original assignment. If the test rejects,
the stable graph colouring merges the first two roots and separates
the last two. Realize it by the separated states in step 4. The resulting
closed tuple, read by one probe, refutes inclusion even under βη.
Both directions are in `test_iff`. Run it both ways for equality.
This decides **comparison of the encoded sets** from the four inputs
at common length. It does not test membership of arbitrary S or X.

## What ω-incompleteness still prevents

[C017](../research/claims/C017.md) compares two right bodies with a
single difference, b versus λw.b w, in the last call. Under βη the
right bodies are equal for every program and every assignment. The
distinction vanishes even on a free variable. `lossCollapses` proves
this directly for the repository's actual `Universal.right`. The same
observation accounts for [C005](../research/claims/C005.md)–[C006](../research/claims/C006.md).
Enumeration of closed terms in [C007](../research/claims/C007.md)
does not repair this inequality.

[Plotkin's 1974 extract](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/calculus-is-incomplete/B81A5539434BAD6282A44BD5F672684D)
states ω-incompleteness for λK with β and η. There are closed P,Q
with P B ≡ Q B for **every closed** B, while P ≢ Q. This quantifier
includes non-normalizing B. No normality of P,Q is promised.
For fresh y, P y ≢ Q y, since abstracting y and contracting η would
identify P and Q. See also [Selinger, Remark 6, p. 7](https://www.mscs.dal.ca/~selinger/papers/combinatory.pdf#page=7).
The ordinary argument below needs precisely this theorem. No ω-rule
is part of ≡.

Put X = λp.p P Q and

    F = λab.b (a K b)       G = λab.b (a J b).

Both inputs are βη normal. At X the original equation would imply
y (P y) ≡ y (Q y). A common reduct of these terms has the same
variable head, so cancellation gives the impossible P y ≡ Q y.
But **every** closed probe with S c₁ ≡ X passes. Its second reading
B is closed and the comparison is B (P B) ≡ B (Q B). The constant
probe λz.X shows this restriction is inhabited. An unrestricted
closed probe can fail, for instance with readings I,I, since the
two sides then reduce to K I and J I, which have distinct βη normal
forms. Extra unused tail binders give the same example at k > 2.
Compare this equation to the reflexive (F,F). The restricted answers
coincide, yet membership at X differs. Thus extensionality alone
cannot turn every fixed first reading into a generic observation.
`fixedFirst` checks this implication from the stated pair assumptions.

### A failed attempt to lose the whole relation

One might replace the final calls in the [C011 construction](../research/claims/C011.md)
by compiled calls of P and Q. It is tempting to infer the guard
A = pack (A J) from equality of the first field in a term
B A V W. This cancellation fails at arbitrary closed B. Under βη every
term is equivalent to an abstraction, so a case split on that condition
can no longer justify the step either.

In fact take B = λuvw.w, so that only the third field survives.
Write D = a K and C(H,B) = D H′ B, where the compiler replaces
U V by D U′ (D V′) under capture-free recursion. With a neutral
variable a, the two terms λa.C(P,B) and λa.C(Q,B) are closed βη
normal. The compiler guards both children of every application.
Those terms are distinct. Literal equality would identify P′ and Q′,
and taking a = λz.I would then give P ≡ Q. By finite separation
some common closed argument list sends them to K and J. The list is
nonempty because the compiled abstractions are βη normal and have one
leading lambda each, while K and J have two. Its first argument A
must already distinguish C(P,B) from C(Q,B), since
post-application preserves equivalence. Thus a closed pair (A,B)
accepts the equation repeating P and rejects the one using Q.
There is no C011-style loss at equal lengths.

## Unequal lengths

For k ≥ 1 let

    Lₖ = λx₁…xₖ.x₁         Rₖ = λx₁…xₖ.x₁ x₁.

All are βη normal. Compare (Lₘ,Lₙ) with (Rₘ,Rₙ). Their respective
codes reduce to λs.s c₁ and λs.(s c₁)(s c₁), independently of length.
So both E sets contain every S. This remains true for open probes.

Take X = λuv.u u. The L comparison gives m−1 and n−1 unused lambdas
above X. These are different βη normal forms whenever m ≠ n. The R
comparison gives those same prefixes above X X. Since X X reduces to
λv.X X, every such finite prefix is β-convertible to X X. Hence
X belongs to the second O only. Exchange the pairs to refute inclusion.
The example works in both orders, including a length of one.
It is the [C018 witness](2026-12-13-arities.md) with its
negative step rechecked under the stronger equality.

A small consequence for equality of sets also covers two different
arity pairs. If each equation has equal lengths on its own two sides,
pad both sides of the shorter equation with the same unused tail.
This leaves its codes unchanged and adds the same unused binders to
both original residuals. They can be cancelled. Thus the common
length may vary between equations, provided the marker sequence is
shared. If either equation has unequal lengths, use L on that equation
and R on the other. The X above still distinguishes them.

## What length means on βη classes

I = λa.a and λab.a b are equivalent. Counting their given prefixes
gives one and two. Their codes normalize to λs.s c₁ and
λs.s c₁ (s c₂). These differ even modulo βη, as an open table
reading fresh a,b gives a and a b. Hence neither the count nor
encoding by that count descends to βη classes.

For a **fixed** length k, congruence gives a well-defined Dₖ on
classes. Conversely apply the codes to a table reading k fresh
variables, then abstract those variables. This recovers the original
class, using the [C019 decoder](../research/claims/C019.md). More
generally for m ≤ n the two codes agree iff the longer body is βη
equal to the shorter body weakened by n−m unused trailing binders.
Indeed padding leaves the code unchanged and brings both sides to
length n. The companion proves this as `fixedCode` and `padded`.
The condition compares bodies modulo βη. After shortening them, it
is literal equality up to α.

| When lengths are counted | When all closed answers determine O |
| --- | --- |
| Count the given β-normal syntax and use those lengths for D | m = n |
| First take full βη normal forms and fix their resulting lengths for D | m = n for those resulting lengths |
| Fix only the input lengths, then normalize fully and recompute D with the new lengths | m = n = 1 for the given lengths |

For the second row the canonical representatives exist because η
contraction preserves β-normality. They are unique by βη confluence,
and a closed normal form still has a positive prefix. The equal case
is the same theorem. The unequal examples are already canonical.

For the third row a given length of one cannot shrink further. For
any other ordered bounds choose unequal effective lengths underneath
them, one and two in an allowed order. Use the previous L,R examples
at those lengths. Expand the neutral body T at the prefix boundary to
λz₁…zᵣ.T z₁ … zᵣ with fresh variables to reach the given count on
each side. There are no new β redexes. Full η contraction returns
the chosen examples. The original solutions are unchanged throughout.
This last row is an ordinary deduction, distinct from Lean's
`classification` and `canonical`, which fix the lengths used by D.

## Scope and next question

This answers the stated solution-set question. It leaves the repository's
[β results](../STATE.md), open-input work and probe-family work separate.
The companion also proves uniqueness of βη normal forms by a parallel
diamond argument. For the standard theorem see
[Selinger, §§4.2–4.4](https://www.mscs.dal.ca/~selinger/papers/lambdanotes.pdf#page=28).
No claim of priority or external review is made.

The remaining formal question for this note is whether a closed ω pair
can be checked internally for the separate fixed-first example. Its
existence is external to the Lean proof. The classification does not use it.

## Route before formalization

Study the separate OpenTCS reading. Keep the approved β problem fixed.
Compare two equations with identical ordered positive lengths and common
markers. First contract η inside each stripped neutral body only. At two
slots test the assignment (X,y) for fresh y. At m slots leave m−1 variables
fresh. Try to transfer its equality pattern to one closed tuple by colouring
the C021 graph by βη classes. Check that C022 states are separated by
actual projections, since β inequality alone does not suffice. Use a closed
decoder. Try the C018 unequal-length pair in both orders. Check the C017
collapse and test the first-slot restriction using Plotkin's actual quantifiers.
Check conversion, finite realization and transfer in a separate Lean companion.
Keep normalizing before counting separate from normalizing inside a fixed prefix.
