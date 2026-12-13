# Inspecting a bounded family under binders

13 December 2026. A008, [issue 22](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/22), base 12a5814. The aim is a finite separator that can also read arguments of recursively defined functions. All equality below is beta conversion.

## One example

Take the two terms λx.x and a. Supply a passive name u. The first returns u and the second has the shape a u. The distinction between λx.a x and a would disappear on every probe. That is the reason for the eta-free hypothesis. A single name can also confuse λx.x with λx.u. Two names u and v distinguish the latter pair, even when those names already occur elsewhere.

## Inspection lemma

Fix finitely many labels and two more labels u,v. Let k be a capacity chosen below. Give each label i a closed passive term Dᵢ. Start with its projection tag as the stack. For the next k+1 arguments, replace stack s by the Church pair ⟨s,x⟩ when the argument is x. Then take a continuation c and return c s. These are finite lambda terms, defined by induction on the number of argument positions still available. [Observer](../formal/FrontierResearch/Observer.lean).

A presentation of a symbol i may be any X with X Dⱼ = Dᵢ Dⱼ for j = u,v. An application is presented by the application of the presentations, up to beta equality. At the first argument of a symbol i require that X act like Dᵢ on that argument too. An abstraction is presented by a value whose applications to Dᵤ and Dᵥ present the two opened bodies. The [inductive relation Seen](../formal/FrontierResearch/Inspect.lean) gives these exact requirements. There is no condition on unrelated arguments.

**Claim.** For beta normal, eta-free syntax of bounded depth, one closed term sends every such presentation to the prescribed closed output for its syntax. The output may differ from term to term. All presentations of the same syntax must yield that output. Here depth counts application and abstraction nodes on a longest path.

1. Open a lambda with the name u or v. At a neutral term append that name as one more argument. The two resulting expressions jointly determine the source. On two lambdas the two renamings of indices, taken together, are injective, even under further binders. On two neutral terms strip the last application. In the mixed case the lambda would have exactly the body obtained by applying the shifted neutral to the bound variable. This is forbidden. Renaming free variables cannot create an eta redex, since it preserves occurrences of every intervening bound variable. [Opening](../formal/FrontierResearch/Opening.lean).
2. At a neutral head with p arguments, append one extra Dᵤ. This puts even a bare symbol into its passive representation. The stack now has the tag, p presented children and the extra entry. Supply k+1 controls. The first k-p become padding on the stack. The next control receives the stack. Its position tells it p. It drops the padding and extra entry by first projections, processes the remaining stack and ignores the p unused controls. This works at p = 0 and p = k. The stack yields the original head tag and each presented child. [Inspect](../formal/FrontierResearch/Inspect.lean).
3. Combine two classifiers by letting the first return the required classifier for the second. This implements arbitrary closed outputs on pairs of observations. Combine the head and children in this way at each arity, and combine the two openings by the inverse from step 1. Unused branches may return I.
4. For termination give a variable rank zero, a lambda rank one plus the rank of its body, and an application rank the maximum of the operator rank and one plus the argument rank. At rank zero inspect the variable directly. At positive rank and depth bound b, open at most b times in succession. Rank cannot increase. Neutral terms have depth at most 2b after padding with these names. Their children have strictly smaller rank than the bound. Thus k = b times 2 to the power of the rank bound suffices, with the extra position already reserved. [Discriminate](../formal/FrontierResearch/Discriminate.lean).

**Uniqueness.** The two openings recover the source *syntax* from the two resulting syntaxes. This does not presume that a presentation reveals its own syntax. The classifier construction uses only the stipulated equations for presentations. If two different syntaxes within the bounds had beta equal presentations, prescribe K on one and J on the other. Congruence would give K =β J, impossible by uniqueness of beta normal forms. Thus [presentationUnique](../formal/FrontierResearch/Discriminate.lean#L98) follows from the classifier. The presenting term itself can reduce to a lambda even when the syntax it presents is neutral.

## Consequence and limit

A closed beta-eta normal marker presents itself. On opening all its binders it uses only passive names. Assign distinct markers their corresponding projections to obtain a closed decoder by the lemma. This is a formal proof of the needed case of [finite separation](../sources/README.md), a classical result. [Observe.decoder](../formal/FrontierResearch/Decoder.lean) needs no decoder hypothesis. No bound is placed on probes in the recovery question. The bound here is on the finite syntax being inspected.

For the next step an active head may compute a different answer on a recorded argument. The obligation is to show that every use requiring passive behavior is on an unrecorded argument. A beta inequality at one open assignment alone does not supply a closed separator of predicates.
