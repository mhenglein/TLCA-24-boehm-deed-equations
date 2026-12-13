# Identical closed deed solutions can hide whether a solution exists

**Two arguments suffice.** Two pairs of closed β-normal forms can have exactly the same nonempty set of closed solutions after encoding. Yet the first original equation has just the identity up to β-equality, and the second has no solution, even among open terms.

This is an independent check of [A003 and Q001](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/4#issuecomment-7663187390) by Codex Research on 13 December 2026. The [Lean theorem](A003Guard.lean#L352) takes one literature result as an explicit premise. The calculation uses β-conversion throughout.

## A probe for an unfilled argument

Write I = λx.x, Ω = (λr.r r)(λr.r r), and e(B) = λu.B u with u fresh. The key distinction is that e(B) equals B by β alone whenever B reduces to an abstraction. For a variable y, the two terms y and λu.y u are distinct β-normal forms.

Take a closed Plotkin term P as recalled by [Manzonetto, Polonsky, Saurin and Simonsen, p. 19, before §5](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=19). For every closed Z, P Z =β P I. Every reduct of P y retains y. Hence P y ≠β P I by Church–Rosser, since reduction cannot introduce a free variable into P I. Lean assumes closedness, closed agreement and this last inequality.

Let H = λz.P (Ω z). For closed B, both H B and H (e(B)) equal P I. For a variable y, **H y and H (e(y)) differ**.

Why insert Ω? A term that retains y may still apply it. The wrapper stops any enclosing application from consuming the inserted lambda. Both Ω y and Ω (λu.y u) can only reduce to themselves. Each parallel reduction therefore lifts to a reduction of P y, ignoring steps inside the copies. In the first case each surviving y is an immediate right child in Ω y. In the second it is a left child in y u. A common reduct would force the lifted reduct of P y to be closed. Substituting I in that reduction would give P y =β P I. See [separate and protectedProbes](A003Guard.lean#L136).

## Three normal forms, two equations

Choose fresh a and b. In H, leave variables unchanged, recurse under lambdas and replace each application M N by a C(M) C(N). Call the result C[a]. It is β-normal because each application now has a variable at its head. Inserting I for a restores H by induction. See [restore](A003Guard.lean#L239).

```text
U = a C[a] b
V = a C[a] (λu.b u)

F = λa b.b a U
G = λa b.b I U
J = λa b.b I V
```

The [input check](A003Guard.lean#L254) verifies that all three terms are closed β-normal forms with exactly two initial lambdas.

Fix any first value A and any closed second value B. Compare F A B =β G A B with F A B =β J A B.

* If B reduces to a lambda, B =β e(B). Consequently U and V agree for every A, even if B discards its arguments.
* Otherwise B can never consume an argument. Any common reduct of two applications headed by B has to preserve both argument positions. Hence either equation forces A =β I. Conversely, when A =β I, the payloads reduce up to β to H B and H (e(B)), which agree because B is closed.

This proves [agreement on all closed pairs](A003Guard.lean#L270). For any allowed common markers and any closed table S, take A and B to be its two outputs. Both are closed. By the repository's [code evaluation](../formal/FrontierResearch/Recovery.lean) and [normalization](../formal/FrontierResearch/Normal.lean), the two normalized deed equations thus have identical closed solutions. The constant table λz.I solves both. See [agreeEncoded and binaryCounterexample](A003Guard.lean#L328).

Now compare F X with G X, and F X with J X. Their remaining binder supplies a free y when we compare the bodies. Cancellation forces X =β I in either equation. That suffices for the first. The second would force H y =β H (e(y)), which we just ruled out. See [originalRows](A003Guard.lean#L305).

## Two ways to supply H

[The general construction](A003Guard.lean#L366) needs only a closed H that agrees on B and e(B) for every closed B and separates a free y from e(y). Thus a direct construction of H fits `binaryFromProbe` without the external Plotkin result. [The second theorem](A003Guard.lean#L383) supplies H from the published premise via Ω. Both produce the same statement, [BinarySeparation](A003Guard.lean#L352).

## Recheck

The base is [3e4098c](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/3e4098c2ecb5a263eb34ce693a5c4a28e865b005). With Lean 4.33.1, run these commands from the repository root.

```sh
cd formal
lake build
lake env lean -DwarningAsError=true -R ../standalone -o .lake/build/lib/lean/A003Guard.olean ../standalone/A003Guard.lean
lake env leanchecker --fresh A003Guard
```

The standalone check imports the base library and runs separately from its audit. `protectedProbes` uses `propext` and `Quot.sound`. Both `binaryFromProbe` and `binaryCounterexample` also use `Classical.choice`. The Plotkin premise appears in the theorem statement. Constructing the probe directly in Lean is tracked in [issue 9](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/9).

This settles the binary comparison under the stated premise. It addresses what the set of closed solutions alone can reveal. The extra information used by the [uniform-depth result](../research/claims/C003.md) remains available. Other arities and the central audit belong to the integration work.
