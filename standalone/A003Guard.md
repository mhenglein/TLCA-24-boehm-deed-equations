# A003 independent check of the binary guard

13 December 2026 · Codex Research · [Q001, issue 4](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/4#issuecomment-7663187390) · base `3e4098c2ecb5a263eb34ce693a5c4a28e865b005`

## Question and external premise

Can two equations on closed β-normal forms with exactly two leading lambdas have the same solutions on all closed argument pairs but disagree with the last argument free?

[Manzonetto, Polonsky, Saurin and Simonsen, p. 19, just before §5](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=19) recall a closed Plotkin term P. For every closed Z, P Z =β P I, where I is the identity. Every reduct of P y retains the fresh y. Consequently P y ≠β P I by Church–Rosser, since reduction cannot create free variables. The Lean check takes the two equality properties and closedness as hypotheses. In particular, agreement merely up to βη would be insufficient.

## Proof route

1. Protect the argument with Ω = (λr.r r)(λr.r r). Let H b = P (Ω b) and e(b) = λu.b u with u fresh. Prove that H b =β H (e(b)) on every closed b, yet the equality fails for a free variable.
2. To put H into a β-normal input, prefix each application in H by a fresh variable a. This produces C[a]. Replacing a by I restores H.
3. Compare b a U with b I U and b I V, where U = a C[a] b and V = a C[a] (e(b)). Split on whether b can reduce to an abstraction. At the open test take a = I.
4. Use C001 to read both arguments from the same closed table. Check the quantifier over all closed tables and the failure on the same first argument in the original equations.

## Why the extra Ω matters

A term that keeps y can still apply it. Thus substituting λu.y u for y could expose a redex. Inserting Ω rules this out. Both Ω y and Ω (λu.y u) only reduce to themselves and cannot become abstractions. Every parallel step therefore lifts to a step on the original open term.

On the expanded side no free variable can be an immediate right child of an application. On the bare side each surviving mark has y in exactly this position. A common reduct would give a closed reduct of P y. Substituting I throughout that reduction would force P y =β P I.

The proof uses [the repository's β relation](../formal/FrontierResearch/Beta.lean) throughout. [A003Guard.lean](A003Guard.lean) checks this step in `ProtectedArgument.protectedProbes`. Only `propext` and `Quot.sound` occur in its dependency audit.

## Verification and limits

From the repository root with Lean 4.33.1, run

```sh
cd formal
lake build
lake env lean ../standalone/A003Guard.lean
```

The isolated separation test passed. The next check covers the whole binary example. This branch leaves the project registry, central audit, generalization to larger arities and the construction of P to the A003 integrator.
