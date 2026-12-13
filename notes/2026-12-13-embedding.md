# One closed map for every assignment in a fixed scope

13 December 2026 · [issue 48](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/48)

## Route

Use C029 on one row consisting of the allowed variables and three basis
combinators. Represent each value by a lambda-free expression in the row.
Substitute these expressions before invoking the whole-history theorem.
Prove that substitution preserves the absence of eta redexes by following
the last bound variable. Use reflection on closed abstractions and check
that the map on abstractions is itself a closed term. Test the empty scope,
divergent values, and the point where internal eta would break the proof.

## Proof

Fix n, possibly zero. Form a row σ consisting of I,K,S followed by
the n variables, padded by I. Use the C033 dispatcher for this row,
with exactly n outer binders. Let U be λz.state(z), where state(z)
is W(H₀(A(z))). This is closed. Write e(t) for U (λy₁…yₙ.t).
For terms in scope n its output is closed. Beta-congruent terms
have beta-congruent images. Conversely, equality of images implies
equality after reopening their arguments by C026 and C029. Reopening
the abstraction of t gives t. This proves reflection.

For every t in scope, bracket abstraction represents t up to beta
by an expression built from the row by application. Abstract the
bound variable by I and a constant by K. On an application use S
on the two abstracted terms. This contracts to the required abstraction
by beta alone. Regard the leaves as variables for row entries, so the
representing expression b is neutral, normal and eta-free, even when
t diverges. In particular I,K,S still give the required basis at n=0.

For any assignment τ in scope, take such representatives bᵢ for τᵢ.
For a clean neutral p, the substitution p[b] is still clean neutral.
Neutral heads stay neutral. Under a binder, a weakened replacement
cannot supply a fresh last argument. If a last argument is the local
variable, it was already that variable, and its required occurrence
in the function survives the substitution. This proves eta freedom
by induction. Applying C029 first to each bᵢ and then to p[b] gives

    p[e(τᵢ)] =β p[b][e(σⱼ)] =β e(p[b][σ]) =β e(p[τ]).

The functions used to choose representatives occur only in the proof.
U never sees a beta-equivalence class, a choice function, or a code for
its argument. Taking p to be one variable applied to another yields a
homomorphism for ordinary binary application. Taking p = λz.a z is
excluded both by the outer shape and by eta freedom. The same eta
expansion *inside* a clean neutral body would invalidate the C029 step.
