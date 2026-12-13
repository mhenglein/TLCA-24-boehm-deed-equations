# Arbitrary solution sets inside a pair

13 December 2026. Codex TLCA-24-universal, A006, base ecc9c05. Ordinary proof and local formal verification.

## Exact question

Can all encoded answers agree when one original equation has no solution and the other codes the solutions of any supplied equation? Yes. The common encoded set may depend on the supplied equation.

## Construction

Let F and G be arbitrary closed programs. For M(x) = N(x) take F = λx.M and G = λx.N. Neither needs to normalize. Let H be the closed witness of [C006](../research/claims/C006.md). Put I = λx.x, K = λxy.x and L = λxy.y. Write ⟨X⟩ = λp.p I X. Projection by L recovers X and projection by K gives I. In particular packing preserves and reflects beta equality.

Use m = n+2 arguments a,b,y₁,...,yₙ. Put T = b y₁ ... yₙ, D = a K and Z = a L. In a program W replace every application U V recursively by D U′ V′. Retain variables and abstractions and shift D under binders. Set C(W,t) = D W′ t. The extra D prevents a redex when W itself is a lambda. Every transformed application has neutral head. For normal t this is a normal expression. If D converts to I after substitution, induction on W gives W′ convertible to W after the same substitution. The induction under a binder uses weakening. Thus for closed W, C(W,t) gives W applied to the substituted argument.

Use the common prefix to close these three bodies.

1. P = T a C(F,Z) C(H,b)
2. Q = T ⟨Z⟩ C(G,Z) C(H,b)
3. R = T ⟨Z⟩ C(G,Z) C(H,λw.b w)

All are neutral beta normal. Every prefix variable occurs, including each yᵢ in T. This is a syntactic assertion. It does not require that an arbitrary substitution preserve the arguments.

## Proof

Fix any tuple and denote its first two entries by A,B. If B converts to a lambda then λw.B w converts to B by beta alone, so Q and R agree. Otherwise every reduct of T and of its extensions retains the outer applications. Confluence lets us cancel those applications one by one. P agrees with either right side precisely if the three corresponding fields agree. Field one forces A = ⟨A L⟩, so A K = I. The compiler now evaluates correctly. Field two requires F (A L) = G (A L). For Q the third field is automatic. For R it requires H B = H (λw.B w), true for every closed B by C006. This proves agreement on every closed tuple, in fact whenever B is closed. Instantiating by the entries of a closed deed test and using [C002](../research/claims/C002.md) gives agreement on the normalized deeds.

Apply only the first argument. Now B is fresh, so cancellation always applies and the third test for R always fails by C006. For Q the first two tests are necessary and sufficient. For open A, moving below the remaining binders weakens A. The two conditions are preserved under substitution and weakening has a left inverse, so this changes neither answer. For closed A the exact set is the beta closure of ⟨X⟩ with X a closed solution. Forwards take X = A L. Backwards apply the two projections. This also proves membership at ⟨X⟩ equivalent to the supplied equation for arbitrary X.

## Controls and limits

M = N gives every packed class. M = I, N = K gives none by distinct normal forms. M = x, N = Ω gives exactly the packed class of Ω, so nonnormalizing witnesses matter. A constant test returning a function ignoring n+3 arguments, then returning I, always passes. A constant test returning Ω always fails because it forces Ω to equal a lambda.

[Compiler](../formal/FrontierResearch/Compiler.lean) and [equation, packInj, rejects, accepts](../formal/FrontierResearch/Universal.lean) check the construction and controls. Local `python3.12 scripts/check_formal.py` passed on Lean 4.33.1 with 250 audited declarations and fresh kernel replay. Independent review and clean reproduction follow. The next question is whether eta-free source terms still permit loss.
