# Sources and scope

Checked 13 December 2026. The links point to the authors, proceedings or archives. No third-party paper is redistributed.

## What was asked

- Corrado Böhm, [TLCA problem 24](https://tlca.di.unito.it/opltlca/problem24.pdf), 2013, sheet updated 4 February 2014, p. 1. The first display concerns a common input to two deeds. The next defines the code. The last asks about one application of each original term. The sheet permits zero initial lambdas and says arbitrary normal forms. It neither prescribes a recovery theorem nor specifies an equality rule for the last display. [Anthology](https://tlca.di.unito.it/opltlca/opltlcase2.html) and [HTML entry](https://tlca.di.unito.it/opltlca/opltlcasu31.html). The [OpenTCS entry](https://www.opentcs.cc/problems/the-equational-meaning-of-deeds/) typesets beta-eta equality and explicitly relies on the July 2014 snapshot. We do not adopt that extra rule.
- Henk Barendregt, [Gems of Corrado Böhm, author version](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27), Coda, p. 27. The presentation at Sapienza in January 2013 is described here. Read both inputs as closed beta normal forms with a common full prefix. The original candidate is closed. The separate letters for candidates matter. See also the [preprint record](https://arxiv.org/abs/1812.02243) and [published Coda](https://www.cs.ru.nl/~henk/HB.Boehm.pdf#page=25), LMCS 16(3), 2020, 15:25, Problem/Koan 6.9. The latter explicitly uses beta for the deed equation but omits the original equation from the final sentence. We use the sheet and the author version to recover that equation.

## Dependencies and related results

- Böhm, Dezani-Ciancaglini, Peretti and Ronchi Della Rocca, *A discrimination algorithm inside λβ-calculus*, TCS 8(3), 1979, pp. 271-291. The exact result used in the paper is [Barendregt, Thm. 4.6, p. 15:18](https://www.cs.ru.nl/~henk/HB.Boehm.pdf#page=18), attributed there to BDCPR79. Compare [Thm. 4.5 in the earlier version](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=19). A common list of closed arguments sends each of finitely many closed terms with distinct beta-eta normal forms to a prescribed closed target by beta equality. Choose projections as targets. This supplies a decoder in ordinary mathematics. [Observe.decoder](../formal/FrontierResearch/Decoder.lean#L144) now constructs one directly in Lean for the marker lists used here. Fixed-arity injectivity in Lean needs no separation theorem. See also [Böhm and Tronci, LICS 1987 abstract](https://lics.siglog.org/1987/BhmTronci-XSeparabilityandLef.html) for stronger separation properties.
- Gordon Plotkin, [The λ-calculus is ω-incomplete](https://doi.org/10.2307/2272645), JSL 39(2), June 1974, pp. 313-317. [Publisher extract](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/calculus-is-incomplete/B81A5539434BAD6282A44BD5F672684D) for the closed quantifier. Hindley and Seldin, *Lambda-Calculus and Combinators, an Introduction* (2008), §7A, Remark 7.3 across pp. 77-78 and Theorem 7.4, explicitly confirm beta equality on each closed argument and failure even with extensionality. [Selinger, § on local interpretation, p. 7](https://www.mscs.dal.ca/~selinger/papers/combinatory.pdf#page=7) gives the fresh-variable consequence in beta-eta. The first paper uses this external existence result. Its Lean transfer takes the closed agreements and one fresh disagreement as premises. The follow-up constructs its own pair in Lean. [Intrigila and Statman (2009)](https://arxiv.org/abs/0903.1374) study adjoining the omega rule, a different question.
- Parallel beta and the complete development proof are standard. See Masako Takahashi, *Parallel Reductions in λ-Calculus*, Information and Computation 118 (1995), pp. 120-127, and the [Abella reconstruction](https://abella-prover.org/examples/lambda-calculus/cr.html). We prove substitution, triangle, confluence and agreement with the least beta congruence locally. [Tian and Norrish, ITP 2025](https://doi.org/10.4230/LIPIcs.ITP.2025.28) treat Böhm trees and separability in HOL4. We import no external proofs.

## Search and limits

On 13 December 2026 the author and a separate search reader checked the title, deed equations, TLCA 24, the Coda, finite separation and Plotkin variants. Searches included web, arXiv metadata and full-text search, HexagonMath-indexed results, GitHub repositories and code. Searches for uniform or bounded omega rules and parallel depth did not identify this exact criterion. GitHub gave zero Lean code hits for both TLCA and deeds, and no matching named repository before creation. The follow-up name search found this repository alone. The [OpenAlex record](https://openalex.org/W2902893852) for the LMCS article returned one indexed citing work (one page checked), Imamura's [2026 study of finite BM-algebras](https://arxiv.org/abs/2610.37108), on fixed points. Searches outside that citation index were relevance ranked. Unindexed work, alternative terminology and incomplete citations limit the conclusion. We found no prior full settlement and make no priority claim. The local contributions are the stated recovery criteria, formal proofs and boundary analysis. The question, finite separation, omega failure and confluence predate this work.

## Whole-set question, checked 13 December 2026

- Richard Statman and Henk Barendregt, [Applications of Plotkin-terms. Partitions and morphisms for closed terms](https://doi.org/10.1017/S0956796899003548), Journal of Functional Programming 9(5), September 1999, pp. 565-575. Theorem 1.5, pp. 566-567, represents the equivalence classes of a Visser partition on **closed** terms. The paper credits Statman’s [Morphisms and Partitions of V-sets](https://doi.org/10.1007/10703163_21), CSL 1998, proceedings published in 1999, pp. 313-322. See especially [§2, pp. 570-572](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6BCD6ACD4331B7DA55CC1987D99A49DB/S0956796899003548a.pdf/div-class-title-applications-of-plotkin-terms-partitions-and-morphisms-for-closed-terms-div.pdf#page=6), Lemma 2.1, Definitions 2.2 and 2.3 and Proposition 2.4. The enumeration and two simultaneous equations transport equality of paired samples to the initial context. Their Theorem 1.5 alone does not assert separation at a free variable. Here the pair is B and its eta expansion, the sample is wrapped in Ω, self-application comes last and the [invariant](../formal/FrontierResearch/Trace.lean#L109) proves exactly the open inequality needed. The proof does not use the full converse about partitions.
- Giulio Manzonetto, Andrew Polonsky, Alexis Saurin and Jakob Grue Simonsen, [The fixed point property and a technique to harness double fixed point combinators](https://doi.org/10.1093/logcom/exz013), Journal of Logic and Computation 29(5), 2019, pp. 831-880. [Author manuscript p. 19, before §5](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=19) recalls Plotkin's stronger persistence property. Every reduct of P x retains fresh x, yet P Z is beta equal to P I for every closed Z. This gives a short independent mathematical route to C006. Given such a closed P, use H = λz.P (Ω z). Both arguments Ω y and Ω (λw.y w) can only reduce to themselves and never expose a lambda. Every reduct after inserting one lifts to a reduct of P x with that term substituted for x. Indeed a step either occurs inside a copy and changes nothing, or already exists before substitution. Every lifted reduct retains x. Thus only the first family of reducts contains a free y as an immediate argument. The common-reduct criterion proves separation. See [the independent handoff](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/4#issuecomment-7663187390) and its [conditional formalization](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/589093759b2c1e9941df42578d42614ccc752720/standalone/A003Guard.lean#L136-L162). C006 constructs H internally.
- The [binary cross-check](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/4#issuecomment-7663457292) was developed in parallel after the A003 plan. It checks the passage to normal equations separately and reuses the four support files from [9231803](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/9231803f77e9f8820c98323706ac4f8203d85102/formal/FrontierResearch). It is project work, separate from the literature.

We reread both problem displays, checked work on omega incompleteness, equations on closed arguments, Plotkin terms, extensionality and deeds, and looked for newer preprints. We inspected titles of all records returned by the OpenAlex citing-work queries for [Statman and Barendregt](https://openalex.org/W2118002604) and [Plotkin](https://openalex.org/W1540909559), respectively 5 and 52 results in one page each. Record-level counts were 6 and 58, so coverage is incomplete. The [2019 paper](https://researchprofiles.ku.dk/en/publications/the-fixed-point-property-and-a-technique-to-harness-double-fixed-/) above is directly relevant. GitHub code searches in Lean for Plotkin paired with “omega-incomplete”, “omega rule” and “deeds” each returned zero hits. The much broader Plotkin and lambda query returned 77. We sampled those results, including [Hstar's existential functional](https://github.com/fritzo/hstar-lean/blob/33cfb7c8843ae9d07e75cecffec684e9b996ae63/Hstar/Archive/PlotkinExists.lean), which treats a different problem. We found no prior classification of these solution sets. Index coverage, language and terminology limit the search. We claim no priority.

## Version 1.0.0, 13 December 2026

The [first unified paper](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/v1.0.0/output/pdf/tlca24.pdf) follows the problem sheet and author Coda cited above. The fresh check confirmed the common prefix and different candidate letters on p. 27 of the Coda, the closed targets of the published Theorem 4.6 on p. 18, and the persistence property before section 5 on p. 19 of the Manzonetto et al. manuscript. The short proof on p. 3 uses that property. Appendices B-E and the Lean proof supply a direct construction. In that version the decoder for general markers was the only external existence result needed to extend the formal recovery statements to every admissible marker list.

The C008-C013 work develops a tuple retraction, fixed tag tests, the single-test lower bound, the guarded embedding and the eta-free boundary. The older search included formal repositories and citation records. A further relevance-ranked search on 13 December checked the title, Plotkin terms, finite closed substitutions, normalizable open terms and recent preprints on the omega rule. It returned the known problem listings and related separation work, including the HOL4 development above. No prior statement of these exact bounds or this embedding was identified. This search does not establish priority.

The [independent eta-free investigation](../notes/2026-12-13-slice.md) suggested focusing on one fixed first entry. The final proof stores two programs in that entry instead of modifying the stream. That argument alone left the all-entry variant open.

## Eta-free inputs, 13 December 2026

We checked the original displays and the author Coda again for [Q002](../research/questions/Q002.md). Requiring the inputs themselves to be eta-free is an additional hypothesis. We keep beta equality throughout. We distinguish a solution of a deed equation from a candidate for the original equation. The two need not coincide.

The finite marker consequence of [Theorem 4.6](https://www.cs.ru.nl/~henk/HB.Boehm.pdf#page=18) is classical. We need only a closed function on distinct closed beta-eta normal markers with projection targets. [C014](../research/claims/C014.md) proves this consequence and also classifies terms that present bounded syntax under the specific inspection in Appendix G. That extra property is used in [C015](../research/claims/C015.md) to realize finite patterns of true and false beta equalities, even when an original instance has no normal form. Finite separation of distinct normal forms alone would not justify this step.

Further searches covered the deed problem and Koan 6.9, omega completeness, normal forms under closing substitutions, simultaneous ground equations, finite partial applicative algebras and recent preprints. Related results included the [HOL4 separation development](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2025.28) cited above. We found no statement of this exact finite substitution result or its recovery consequence. These searches are incomplete and do not establish priority.

## Sharp boundary and the literal marker list, 13 December 2026

Rechecked [the original sheet, p. 1](https://tlca.di.unito.it/opltlca/problem24.pdf)
and [the Coda, p. 27](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27).
The sheet gives the marker list in argument order, names Church numerals
separately and permits zero leading lambdas. The Coda uses a common length
and asks about closed solutions. [C019](../research/claims/C019.md) tests
the injectivity assertion at varying lengths. [C020](../research/claims/C020.md)
handles the literal positive numerals by cyclic projection selection.

The [OpenTCS listing](https://opentcs.cc/problems/the-equational-meaning-of-deeds/)
restates the question. Searches for the problem title, deed equations with
Böhm and eta, arXiv, and indexed GitHub formalizations did not locate a
proof of this particular sharp boundary or ordered-length classification.
These were targeted searches. The problem lists and search results do not
establish priority. The count, the arity comparison and the decoding
argument are developments in this repository, with prior dependencies as
recorded above.

## Effective comparison, 13 December 2026

Greg Nelson and Derek C. Oppen,
[Fast Decision Procedures Based on Congruence Closure](https://people.eecs.berkeley.edu/~necula/Papers/NelsonOppenCong.pdf#page=2),
JACM 27(2), April 1980, pp. 356–364. See §2, pp. 357–359 for
merging equivalent vertices of a finite term graph. That work concerns
uninterpreted functions. [A010](../research/approaches/A010.md) uses the
same congruence rule. It also needs an exact reduction across lambda
binders and closed lambda terms realizing a stable table. The 1980 paper
is not evidence of these additional steps. The targeted searches above
and the original problem sources did not establish priority for this
particular decision theorem. No novelty claim is made.

## Uniform probes and the open-term embedding, 13 December 2026

The comparison concerns [C034](../research/claims/C034.md), the lemma
behind [C035](../research/claims/C035.md). For fixed n the closed term U
takes an actual n-fold abstraction. On this representation it reflects
beta equality and preserves clean neutral operations, including ordinary
application in the target. It need not send the basis combinators to
themselves. We do not assert that it preserves every abstraction.

- Henk Barendregt, [Discriminating coded lambda terms](https://ir.cwi.nl/pub/13471/13471D.pdf#page=3), [CWI record](https://ir.cwi.nl/pub/13471), 1 December 1994. Proposition 1.3 and Theorem 1.5 on p. 143 distinguish quotation from evaluation. The evaluator credited to P. de Bruin takes a code and environment. Theorem 2.7 and Corollary 2.8 on p. 146 treat constructors. [Theorem 3.3](https://ir.cwi.nl/pub/13471/13471D.pdf#page=7), p. 147, gives Mogensen's evaluator, with the proof credited there to Böhm and collaborators. See also Torben Æ. Mogensen, [Efficient self-interpretation in lambda calculus](https://doi.org/10.1017/S0956796800000423), 1992, §§2–3. Appendix O uses codes internally for a structural enumeration and an evaluator with restricted reduction paths. It never quotes the arguments of U.
- [Statman and Barendregt (1999)](https://doi.org/10.1017/S0956796899003548), Definition 1.6 and Lemma 1.7 on p. 567 and Proposition 1.9 on p. 568. A morphism there is effective on codes and respects beta equality. Left application by a closed term gives such a morphism. This definition does not require reflection or preservation of application. The pair identification in Appendix M adapts their §2 construction. Here the samples contain the same operator used to identify them. The projection and weight proofs handle that dependency.
- Peter Selinger, [The lambda calculus is algebraic](https://www.mscs.dal.ca/~selinger/papers/combinatory.pdf#page=7), 2002, author manuscript §2.1, pp. 7–8, Proposition 8. The internal model of adjoining an indeterminate uses a derived application a • b = s a b. C034 instead uses ordinary application of closed terms in the image.
- Thorsten Altenkirch, Ambrus Kaposi, Artjoms Šinkarovs and Tamás Végh, [Combinatory Logic and Lambda Calculus Are Equal, Algebraically](https://doi.org/10.4230/LIPIcs.FSCD.2023.24), FSCD 2023, abstract and §§1.1–1.2. This formalization in Cubical Agda treats context-indexed syntax with extensional conversion. Our use of bracket abstraction in Appendix K is elementary and uses beta alone.

A targeted search covered the original sheet and Coda, recent work under
the deed title, open-term evaluators, morphisms of the closed term algebra,
combinatory algebra embeddings and related mechanizations. We did not
locate the exact fixed-scope statement or the resulting injective map of
candidates in those sources. This is a limited comparison. It cannot
establish a first discovery or close every reading of the koan.

## Which probes suffice, 13 December 2026

We rechecked the [2014 sheet](https://tlca.di.unito.it/opltlca/problem24.pdf)
and [author Coda](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27).
They motivate the comparison of closed solution sets. Neither specifies
the fixed-probe problem or a Boolean readout. [C037](../research/claims/C037.md)
to [C041](../research/claims/C041.md) treat this further question.
The choice of a label for each beta class and the total extensions
in the proof need no effective representative.

- [Statman and Barendregt, 1999](https://doi.org/10.1017/S0956796899003548),
  Definition 1.6 and Lemma 1.7, p. 567, concern effective maps of closed
  terms that respect conversion. The forced action in C037 instead starts
  on a fixed open scope and must also reflect equality, preserve ordinary
  application and respect a right action of abstraction arguments.
- Mikołaj Bojańczyk, Bartek Klin and Sławomir Lasota,
  [Automata theory in nominal sets](https://lmcs.episciences.org/1157/pdf#page=6),
  LMCS 10(3), article 4 (2014), Example 2.5, p. 6. Under the full permutation
  group ordered pairs have two orbits, according to equality. This standard
  fact explains the swaps in Appendix S. We prove the two-swap realization
  directly in Lean. The independent coordinate actions and the two decoder
  laws apply to the generated probe relation. No finite support restriction
  or theorem about recognizable languages is used.

Searches by the deed and koan titles, beta conversion of substitutions,
open-term embeddings, omega incompleteness, equality patterns, recent
preprints and indexed formalizations found no prior theorem giving this
probe classification. The searches include the older references above
and the [OpenTCS entry](https://opentcs.cc/problems/the-equational-meaning-of-deeds/).
This is a bounded source comparison, with no inference about priority.
The [review note](../docs/external-review.md) links the journal's current
author guidance separately from mathematical sources.

## Two probes at the identity, 13 December 2026

[Q005](../research/questions/Q005.md) concerns a chosen family of
tests. [Böhm's sheet, p. 1](https://tlca.di.unito.it/opltlca/problem24.pdf)
and [Barendregt's Coda, p. 27](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27)
give the two equations. Neither asks this specific finite-family question.
The [one-mark construction](../research/claims/C044.md) adapts the
identifications of [Statman and Barendregt, §2, pp. 570–572](https://doi.org/10.1017/S0956796899003548)
through Appendices K–O. The extra step here is to sample applications
only and keep a second invariant for the bare parameters. The
[earlier exact probe](../research/claims/C033.md) need not belong to a
given family. The source check makes no claim about priority.

## Deeds as probes, 13 December 2026

[Q006](../research/questions/Q006.md) restricts the test itself to
the definition on [Böhm's sheet, p. 1](https://tlca.di.unito.it/opltlca/problem24.pdf).
The sheet asks what solutions reveal and does not require such tests.

Henk Barendregt, [A characterization of terms of the λI-calculus having a normal form](https://doi.org/10.2307/2273041),
Journal of Symbolic Logic 38(3), September 1973, pp. 441–445.
[Corollary 2.14, pp. 444–445](https://scispace.com/pdf/a-characterization-of-terms-of-the-lambda-i-calculus-having-497t2c06sm.pdf#page=6),
gives a shared argument list sending a finite family of closed terms
having normal forms to I. The proof covers the λK setting too.
Corollary 2.15 on p. 445 uses that fact to simulate K with a finite
restriction on the second argument in the λI-calculus. The shared
reduction to I is prior work.

In [Lemma 11](../output/pdf/tlca24.pdf#page=38), the markers are
already β-normal. A length bound as in Appendix P.2 gives explicit
βη-normal arguments, this time returning I. The guarded compilation
from Appendix A.5 delays an arbitrary closed program. Reusing the
input variable supplies the original marker to that program and
prevents η-contraction at the head binder. This preserves readings,
including divergent ones. It does not require arbitrary interpolation
on indistinguishable markers. The pair uses [C045](../research/claims/C045.md)
and its separate decoding hypothesis. The bounded source review
covered simultaneous solvability, separation of finite sets and the
original equations. We make no claim of priority.

## Information, individual candidates and decidability, 13 December 2026

The [TLCA sheet](https://tlca.di.unito.it/opltlca/problem24.pdf#page=1)
specifies a closed normal form with one initial abstraction as a deed.
Its final question gives no effectiveness criterion and does not require
the test itself to be a deed. [Barendregt's Coda](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27)
motivates the comparison of solution sets. The closed-input, fixed-arity
interpretation and the decision questions are stated separately.
The [OpenTCS listing](https://www.opentcs.cc/problems/the-equational-meaning-of-deeds/)
is marked unverified, follows the 2014 snapshot and writes βη equality.
The original sheet leaves equality unqualified. Here the main results
use β. See the [separate variant](../notes/beta-eta.md) for the other rule.

[C051](../research/claims/C051.md) applies the shared argument list
of C046 to head forms with arbitrary arguments. The explicit length
bound discards those arguments without reducing them. The older
Barendregt corollary above concerns terms with normal forms. The
extension to paired equations uses the closed versus fresh witness
[C006](../research/claims/C006.md). [C052](../research/claims/C052.md)
uses the same witness with a new guard and the tagging argument.

H. Barendregt, [The Lambda Calculus, Its Syntax and Semantics](https://shop.elsevier.com/books/the-lambda-calculus/barendregt/978-0-444-87508-2),
revised edition, Studies in Logic 103, North-Holland, 1984,
§6.6, Theorem 6.6.2, Definition 6.6.3 and Corollary 6.6.4.
The text credits Scott (1963). The corollary for closed combinators is
essential. A nontrivial subset of the closed terms invariant under
β-conversion cannot be recursive. Apply this to unrestricted closed
programs, then reduce to the promised normal inputs by the effective
wrapper. The syntactic promise alone is not invariant.
[The formal diagonal](../formal/FrontierResearch/Diagonal.lean#L67)
uses the existing syntax codes and a λ-program model directly. The
formalization contains no appeal to Scott as an axiom. The original
1963 item was not used as a primary text.

The update checked the original wording, the Coda, the book's
closed-term corollary, and searches for deed equations, the TLCA
number and undecidability. No priority inference follows from the
absence of a matching result in this bounded search.

## Finite observations, reuse and recognition, 13 December 2026

Böhm's [problem sheet](https://tlca.di.unito.it/opltlca/problem24.pdf)
uses X in both equations. [Barendregt's author version](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27)
separates the two candidates. Theorem 15 formalizes one universal
reading of the first notation. Neither source prescribes our query
or recognition model. A fresh search for the problem title, number,
deeds and λ-calculus results found the
[OpenTCS entry](https://opentcs.cc/problems/the-equational-meaning-of-deeds/)
pointing to the original, without a proof of these claims. No priority
claim follows from this limited search.

- T. Pitassi, M. Shirley and A. Shraibman, [The Strength of Equality
  Oracles in Communication](https://morganfshirley.com/papers/equality-oracles.pdf#page=6),
  ITCS 2023, 89:6–7, Definitions 9–11, [publisher](https://doi.org/10.4230/LIPIcs.ITCS.2023.89).
  Equality of two independently computed labels is the same abstract
  query model. Their decision trees allow labels to depend on history.
  Theorem 14 supplies the specific clean λ-terms and an elementary
  count. It does not use a lower bound as a black box.
- H. Barendregt and E. Barendsen, [Introduction to Lambda Calculus](https://www.csc.kth.se/utbildning/kth/kurser/DD2471/moddb10/lankar/barendregt.94.pdf#page=22),
  revised October 1994, §3, Theorems 3.13–3.14. We use definability
  of a total bounded machine test on numerals. Definability on
  terminating inputs alone would not ensure the divergence promise.
- A. Lancelot, [Separating Terms by Means of Multi Types, Coinductively](https://drops.dagstuhl.de/storage/00lipics/lipics-vol336-types2024/html/LIPIcs.TYPES.2024.4/LIPIcs.TYPES.2024.4.html),
  TYPES 2024, LIPIcs 336 (2025), article 4, §2 before Definition 1.
  This states the standard weak head normalization fact used to
  transfer negative runs. We do not use the paper's type equivalences.
  Our rigid predicate concerns β-convertibility to a lambda. It does
  not require a variable at the head.

[C059](../research/claims/C059.md)–[C061](../research/claims/C061.md)
give the syntax diagonal and the scope of the ordinary simulation.
The application of Scott's theorem described above is a separate
argument against total decision.

## Finite observations on genuine equations

Checked 14 December 2026. [C064](../research/claims/C064.md) and
[C065](../research/claims/C065.md) concern exact β-equality at a
finite sequence of hidden-equation probes. They do not identify
any strategy suggested in the historical problem.

- Beniamino Accattoli, Claudia Faggian and Giulio Guerrieri,
  [Factorization and Normalization, Essentially](https://arxiv.org/abs/1908.11289),
  v2, 27 November 2019, [§3, p. 10, Lemma 9](https://arxiv.org/pdf/1908.11289#page=10).
  The parallel contraction cost counts occurrences in the **reduct**
  of the body. We use a de Bruijn simultaneous-substitution version
  and pull back the head machine on terms convertible to a variable.
  This source supplies the index and substitution principle. It does
  not concern deed equations.
- Jörg Endrullis, Dimitri Hendriks, Jan Willem Klop and Andrew
  Polonsky, [Discriminating Lambda-Terms Using Clocked Böhm Trees](https://arxiv.org/abs/1212.0401).
  Related work on distinguishing terms with equal ordinary trees.
  The period proof uses a direct invariant of finite reducts, without
  assuming a clock comparison theorem for our self-applications.

Searches for the original question, lambda equations defining Church
numerals, cycles and weak fixed points did not establish priority for
the combination. The arithmetic of returns is elementary. No priority
claim is intended.

## Totality and computability

Checked 13 December 2026. Walter Dean, [Recursive Functions](https://plato.stanford.edu/entries/recursive-functions/), Stanford Encyclopedia of Philosophy, §2.2.2 Theorem 2.3 on Kleene's normal form, Proposition 3.9 and Definition 3.15 on computable enumeration, quantifier classes and the example TOT. These supply standard background for [C067](../research/claims/C067.md). The bounded simulation and syntax interpretation there are ordinary mathematics. The [Lean reduction](../formal/FrontierResearch/Hierarchy/Reduction.lean#L19) starts with a primitive recursive matrix. The source does not treat the deed problems or supply that reduction. We make no priority claim.

## Source fingerprints

SHA-256 over the PDF responses fetched on the date above, without local archiving.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| problem24.pdf | 51239 | d7521efa51f6aac43b33335bae3218aef7ae938d9865ab0271a8a1a3066b23be |
| CBM.v2.pdf | 202103 | ea389dfb3c4b3947ec859ab684752ca5d9bd7cd49c86266899ab732a9befcb06 |
| HB.Boehm.pdf | 694358 | 366f7ff7c66c80ef1e2b94c9c77101567ec44982a9499a7243629e238aa98d02 |
| Statman and Barendregt, publisher PDF | 258316 | b5c30e5d131114a1a1591bb8e90ffffe02d29118728579cfc92d321dfce9a7e4 |
| Manzonetto et al., author manuscript | 583139 | 150852c0dbbb108ec744f7a7fee35cf8d9c030690cd7c597387abff7847ba72b |
| Nelson and Oppen, Berkeley copy | 565731 | 8fe33bbf2ce738421e6038fc2dd8e52442ad4784e108fa63cb7297365f410a5f |
| Barendregt, CWI PDF | 774354 | cc60189926f71fe11c52d62c24de9c0b15405a88b6b5f9047abc84622885f4e3 |
| Selinger, author manuscript | 191986 | 9181e69111610badb14d4afa1a546af908bd24405867a17470f5f5eb09a21dd4 |
| Altenkirch et al., FSCD proceedings PDF | 703694 | bc4833c105129e3ba88b37b4f30323caed17410dab1c381bd57132726c4cf8c1 |
| Bojańczyk, Klin and Lasota, LMCS PDF | 452576 | 34f8941537d09fb1e89166469087a6accd10a107dbbb9c360d3e8d57fe6cd8af |
