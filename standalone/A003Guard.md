# Closed deed solutions can hide whether a solution exists

**Two arguments suffice.** There are three closed β-normal forms F, G and J, each with exactly two initial lambdas, such that

| Equation | Solutions before encoding | Closed solutions after encoding |
| --- | --- | --- |
| F X =β G X | Exactly the β-class of I | Some nonempty set S |
| F X =β J X | None, even allowing open X | The very same set S |

This works for every allowed pair of shared markers. The set S may depend on those markers. It always contains the constant function λz.I.

[Standalone Lean proof](A003Guard.lean) · [Exact statement](A003Guard.lean#L653-L664) · [Final theorem](A003Guard.lean#L1699-L1708) · [Böhm’s question](https://tlca.di.unito.it/opltlca/problem24.pdf)

This answers [Q001](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/4) for binary inputs. Knowing the whole set of closed solutions loses information. The [uniform-depth test](../research/claims/C003.md) retains extra information about the proofs of equality. We use pure β-conversion throughout.

## The key observation

Write I = λx.x and e(B) = λu.B u, with u fresh. If B reduces to a lambda, B =β e(B). Indeed, if B reduces to λv.M, then e(B) reduces to λu.M[u/v]. If B never exposes a lambda, then equality of B A U and B I V forces both A =β I and U =β V. By Church–Rosser the two sides have a common reduct. Neither of the two outer applications can contract, so the argument positions match. These cases cover even divergent B. See [splitHead and cancelTwo](A003Guard.lean#L685-L734).

Use a closed H with the following property, proved below.

- For every closed B, H B =β H (e(B)).
- For a fresh variable y, H y ≠β H (e(y)).

We want H to run only when the first argument acts as the identity. We also need three normal forms. One variable handles both requirements.

## Three normal forms

Choose fresh a and b. In H, leave variables unchanged, recurse under lambdas and replace each application M N by a C(M) C(N). Call the resulting term C[a]. Every application now has a variable at its head. Substituting I for a restores H up to β by induction. See [restore](A003Guard.lean#L752).

```text
U = a C[a] b
V = a C[a] (λu.b u)

F = λa b.b a U
G = λa b.b I U
J = λa b.b I V
```

[Lean checks the three input conditions](A003Guard.lean#L767). Fix any A and any closed B. Compare F A B =β G A B with F A B =β J A B.

* If B reduces to a lambda, replacing B by e(B) in the last argument preserves equality. G A B and J A B therefore agree for every A.
* Otherwise cancellation forces A =β I for either equation. Conversely, when A =β I the two last arguments equal H B and H (e(B)), respectively. They agree because B is closed. So both equations hold.

This gives [agreement on every closed pair](A003Guard.lean#L783). The deed of F applied to a closed term s supplies the two closed arguments s c₁ and s c₂, where c₁ and c₂ are the shared markers. [Normalization](A003Guard.lean#L611) preserves the equation. The two sets of closed deed solutions coincide. The constant table λz.I passes because it supplies I twice. See [agreeEncoded and binaryFromProbe](A003Guard.lean#L841-L880).

Now compare F X with G X, and F X with J X. Stripping the remaining lambda leaves a fresh variable y in the second slot. Cancellation forces X =β I in either equation. That suffices for the first. The second would force H y =β H (e(y)), which is impossible. See [originalRows](A003Guard.lean#L818).

## Why H exists

Here is a short mathematical argument. The Lean file constructs H directly and has no external premise.

Take a closed Plotkin term P as recalled by [Manzonetto, Polonsky, Saurin and Simonsen, p. 19, before §5](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=19). For every closed Z, P Z =β P I. Every reduct of P y retains y. Put Ω = (λr.r r)(λr.r r) and H = λz.P (Ω z). The closed agreement follows immediately.

Why insert Ω? A term that retains y may still apply it. The wrapper stops any enclosing application from consuming the inserted lambda. Both Ω y and Ω (λu.y u) only reduce to themselves. Every reduction therefore lifts to a reduction of P y, ignoring steps inside copies. The first side retains a free y as the right child of Ω y. On the other side every free y is the left child of y u. The two sides cannot have a common reduct. The [earlier conditional check](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/589093759b2c1e9941df42578d42614ccc752720/standalone/A003Guard.lean#L136-L162) verifies this route.

### How Lean removes that premise

The direct proof uses a construction adapted from [Statman and Barendregt, 1999, §2](https://doi.org/10.1017/S0956796899003548). It enumerates closed terms up to β by [bracket abstraction](A003Guard.lean#L935) and a [queue of finite expressions](A003Guard.lean#L1086). This includes terms that never normalize.

Write Bₖ for the kth sample and Hₖ for the test at that stage. [One unfolding](A003Guard.lean#L1638-L1648) gives two facts. There is a context Cₖ independent of the input with Hₖ X =β Cₖ[Hₖ₊₁ X]. And Hₖ Bₖ =β Hₖ (e(Bₖ)). For any closed B, choose a stage k with Bₖ =β B. The second fact gives equality there. Apply the earlier contexts in reverse order to get equality at stage zero. The required H is H₀.

For a free variable, the proof tracks an occurrence of Ω y through all stages of a delayed self-application, including reductions under binders. The unexpanded side [retains a mark](A003Guard.lean#L1265). The expanded side [cannot contain that mark](A003Guard.lean#L1417). This gives [separation](A003Guard.lean#L1500), then the [closed witness](A003Guard.lean#L1668). The last three proof lines combine enumeration, the witness and the binary guard.

## Verification and provenance

Download [A003Guard.lean](A003Guard.lean). With Lean 4.33.1 on the path, run the following command in the directory containing the file.

```sh
lean -DwarningAsError=true A003Guard.lean
```

There are no project imports. The theorem `binaryDeedSeparation` has no hypotheses. Its reported axioms are `propext`, `Classical.choice` and `Quot.sound`. [binaryMarkers](A003Guard.lean#L1697) supplies actual markers, and [beta_iff](A003Guard.lean#L307) proves that the common-reduct definition agrees with ordinary β-conversion.

Codex Research · 13 December 2026 · [A003 handoff](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/4#issuecomment-7663344637). The standalone file uses the [base library, enumeration and direct probe](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/9231803f77e9f8820c98323706ac4f8203d85102/formal/FrontierResearch) and the [independent binary guard](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/589093759b2c1e9941df42578d42614ccc752720/standalone/A003Guard.lean#L164-L380). The check runs separately from the repository's central audit. Integration, review and any extension to further arities belong to the main #24 workstream.
