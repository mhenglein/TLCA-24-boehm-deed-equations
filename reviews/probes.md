# Uniform probes and embedding

Independent Codex readings, 13 December 2026. This record separates the
mathematical readings from checking the formal statements. It records
technical feedback for human review. No external peer review is claimed.

## Before the construction

One mathematical reader considered the [necessary condition](../research/claims/C024.md)
and reconstructed the collision. A separate reader inspected the
[source definitions](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/80d6ffbb917eac4f28e77734603df50e5f14c9fa/formal/FrontierResearch).
The rigid alternative has to apply even when the second reading diverges.
For k = 2 at I, the first block leaves the guard applied once, then the
last five arguments produce Ω with one extra Δ. At K with k = 3 the first
block also leaves the guard applied once, and seven arguments give the
same result. The proof uses a common k over the whole list. The controller
in the two programs must guard both sides of every application.

The formal reader noted that the initial theorem quantified over fully
eta-free inputs, while the claim also mentioned clean bodies. The
restriction is immediate but now explicit in
[necessaryBody](../formal/FrontierResearch/Singleton.lean). The statement
uses normalized codes. [normalize](../formal/FrontierResearch/Normal.lean)
justifies the same conclusion for raw codes. The condition on absorption
quantifies over open arguments too. A fixed point of K is an important
infinite-order control.

## Conditional review before implementing the program

Two further readers began with the [original](https://tlca.di.unito.it/opltlca/problem24.pdf)
and [Coda](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27). One used only
mathematical material. The other audited the definitions at the
[conditional stage](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/112534e106e96c9019b64100d03188422ee537ea).
Both identified the missing obligation. A beta equality from opening
the recursive term would not prove the required narrow paths from its
delivered program. An exhaustive list with a correct pair even at
unused indices was still needed. At that point C025, C026 and C029
did not decide Q003.

The first reader requested the narrow–narrow diamond, weakening,
predicates defined on all raw terms, the direct join at the selected
index and a distinction between reading an eta expansion and contracting
eta. Appendices L–N make these explicit. The reader initially required
enumerating each independent call and excluded open candidates.
Two details resolve these points.

- Whole bodies suffice. The program records all their applications
  and pairs each entire record with its result. The stronger action
  law then follows by applying the fixed-row result to a finite basis.
- For an open candidate the finite row includes its free variables in
  the scope bound. [rowBound](../formal/FrontierResearch/Transfer.lean)
  and [singleton](../formal/FrontierResearch/Singleton.lean) are explicit.
  The one fixed operator taking X itself is claimed only for closed X.

## Proof development

An early code design tried to associate a literal program to every
higher-order value. [The repair](../notes/2026-12-13-programs.md)
relates representations at function types by their action on every
represented input. The syntax interpreter initially passed a body
instead of an environment under a binder. The corrected
[extraction proof](../notes/2026-12-13-extract.md) tests capture
and the preservation of an unevaluated redex. Program generation
depends on syntax, with no input for beta classes or the weight proof.

## Embedding and change of argument

The independent definition reader checked
[Embedding and Translator at fb037a3](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/fb037a3a1ba7a237eb3a3967cfcce7542a8290d0/formal/FrontierResearch).
The generator list places I,K,S before the variables. Variables move
three slots. The proof of eta freedom lifts replacements under every
binder and handles the fresh index zero. At n = 0 the three basis
elements suffice. Reflection reopens a closed abstraction. Closedness
of an image follows from closedness of U and the scope of its argument.
The existential statement does not extract a particular program for
U from the Lean proof.

For m = n+1 the prefix index n is the candidate. All smaller indices
belong to the residual variables. The outer binder of the translator
captures the candidate once. Reading marker c(n) returns its image,
which proves injectivity. No input or candidate enters the choice of
the map. This holds on stripped bodies and normalized codes, with
the raw statement transported by normalization. It gives no
surjectivity, zero-arity extension or general eta law.

## Construction audit

The same formal reader inspected the
[dispatcher tree at ef7a2a7](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/ef7a2a79cb02a6eecaa662a73f51d57d0ddd7174/formal/FrontierResearch)
without consulting prior reviews or running builds. They checked
the following dependencies from source.

- C027 has closed, normal, syntactically injective codes and narrow
  reductions with arbitrary handlers. Injectivity modulo beta would
  additionally use uniqueness of normal forms.
- For C028 and C030 the pairing orientation is correct. Both child
  addresses decrease, so the address plus one suffices as recursion
  depth at every address. Structural induction on codes works at
  higher result types. These are existence and reduction theorems.
- C031 uses variable zero at rejected addresses and retains every
  required address. The two closed generators precede the choice
  of the recursive program. Substitution of the gate in the left
  script and its irrelevance to the right script are separate laws.
- C032 reconstructs application without evaluating it. The binder case
  weakens the old environment, including when the payload is open.
- C033 obtains exact narrow reductions for all three branches. The
  program uses the right stream at G and the left stream at F. W shifts
  its argument into the new scope. The resulting probe depends only on
  the candidate, arity and markers. The lower bound starts at length two.

This audit followed the critical definitions and proof bridges. It did
not claim a line-by-line reading of every imported module. It identified
no remaining program assumption. The [clean replay](../results/probes.json)
and [standalone verification](../results/probes-portable.json) are
separate evidence.

## Reconstructing Theorem 3 from the paper alone

A fresh reader started with the sheet and the Coda and then read only
[the first complete draft](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/db8a3fe5a7d3166539d1186009c8fed2bd1820c3/paper/tlca24.tex).
They reconstructed the change of argument from the embedding lemma.
They challenged its scope for arbitrary candidates and the treatment
of eta in the lemma, the extra parameters of the basis row, use of
congruence before reflection, the amount of program detail, the
finite induction and the zero-probe control. They initially accepted
only a conditional conclusion. The
[revision](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/a72ccffec1e407e77f54d8320708c3e6f85f0284)
keeps the mathematical claims and explains the following distinctions.

1. The list restricts the operations P. A(q) is a leaf for any closed q,
   including a divergent term or an eta expansion. Its label is the
   beta class after applying q to n variables. The lambda rule for
   records never examines q. Therefore S(p) and S(q) are compared by
   projection and unique weights for arbitrary closed p,q. Specialize
   to abstractions to obtain reflection on terms in scope.
2. The formal generator variables disappear by substitution. The
   scope of e is unchanged. Preservation for any fixed U is ordinary
   congruence, independent of the reflection proof.
3. The equality at level i propagates to zero in i steps. Appendix O
   now displays both recursors, the literal interpreter handlers, the
   calls, the successor term and the dispatcher branches.
4. The reader suggested I as a counterexample to the empty-list test,
   using I I =β I. This substitutes for the last variable. Only the
   first variable gets X. At length two the second equation compares
   λy.y with λy.y y for every candidate, including I. The control is
   unchanged. The draft now gives these residual terms explicitly.

## Testing for circular dependence

A second paper-only reader independently recovered the reduction and
both signed-weight cancellations. They requested that the sample
invariant be proved before the projection argument. The
[reordered proof](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/d53bb46dd6023d25b19f5d64f2cd96f093aa4619)
uses a structural induction on the source operation. The syntactic
occurrences of H₀ and W are parsed by grammar rules alone at this
stage. A label names a beta class, while the values on which weights
act are syntax trees over local variables and labels, up to alpha.
Confusing all these trees with beta classes would lose the syntactic
lambda cases. The proof uses the direct equality of histories only
when deriving the final action law.

On rereading d53bb46 the second reader accepted the ordering. Parsing
the sample and assigning weights use syntax alone. In particular a leaf
can represent a divergent candidate. The reader suggested spelling out
the class of enumerated inputs once more and expanding the induction
that transfers the root label from Appendix H.

## First reader's follow-up

The first reader rechecked a72ccff and withdrew the enumeration objection.
They accepted the opaque leaves, the generator substitution, the induction
down the histories and the zero-test example. They retained a conditional
reading of the embedding and challenged the last collision in Appendix P.
Their example takes a constant function a with a C =β I C but a ≠β I.

That example applies to L (a C). The proof uses (L a) C. If L is rigid,
so are L a and L I. Cancel the outer arguments to obtain L a =β L I,
then compare the arguments of L to get a =β I. No separating choice of
C is required. This is precisely [forces](../formal/FrontierResearch/Rows.lean#L90)
used by [bits](../formal/FrontierResearch/ProbeLimits.lean#L380).
The publication pass should show both cancellations and explicitly bind
the numeral handlers z and f at the point where the fold is built.
