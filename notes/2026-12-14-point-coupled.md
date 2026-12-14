# A comparison with the same datum on both sides

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `1944ae2b9d79e2ce7aeb0de54153ab7e0a2dabb3`

## Question and route

[C073](../research/claims/C073.md) blocks an uncoupled terminal.
Can one at least realize, on arbitrary open k,p,t,u, the precise test

    X k p t =β X k p u  iff
       t =β u  or  (k I =β p  and  {t,u} = {p,ηp} modulo β)?

Keep raw k and p up to β. The equality should come from pure λ syntax
and remain valid under every substitution including under binders. A
full lower bound also needs a positive argument on arbitrary expressions
and a finite system enforcing the column transitions.

1. [C070](../research/claims/C070.md) realizes sampled identifications
   but closes the samples. Implement a merger M(r,s,x) for a single
   pair of **open parameters** r,s. Use two protected calls with rules

       F(r,x,z) → F(r,r,J(x,z))       G(s) → J(s,G(s)).

   Set M(r,s,x)=F(r,x,G(s)). The branches overlap on r and s.
   Assign G weight zero and F weight f(x)+weight(z) for any invariant
   integer test on β-classes with f(r)=f(s). Let J(x,z) contribute
   f(x)−f(r) in addition to weight(z). Keep β-equivalent copies of r,s
   in each call. Complete a parallel reduction of a call as in C070.
   This should prove that no other classes merge.
2. Use disjoint injective data constructors L and R. First identify
   L(t₀) with R(r). Then identify the images of L(t₁) and R(s)
   in this quotient. On the L side this identifies t₀ and t₁ exactly
   when r=s or they were already equal. Test degenerate parameters,
   either order and arbitrary nonterminating data.
3. Take t₀=p, t₁=ηp, r=k I, s=p. Put the answer under a rigid head
   carrying the two raw parameters and abstract k,p,t. Check that the
   universal guard with p=k I holds as an equality of normal templates.
   Verify that it does not collapse fresh p at k=I. Then test this
   concrete candidate on arbitrary input pairs. Separate a failure
   of the proposed proof by closing tails at X from a failure of
   Point itself, in light of [C071](../research/claims/C071.md).

## Additional falsification plan

If the coupled guard holds at the candidate and has a nontrivial
denial at p=b for every closed literal k I, then a **single** exact
row is impossible. Indeed take its actual last reading B and delay
that literal B into a closed normal thunk. Any exact row must preserve
the abstract guard. At that row the guard forces the equation for b=B.
The original at fresh b is still false. This diagonal argument chooses
the equation after the probe. A proof for all probes simultaneously
needs a single fixed pair of equations instead.

Test the different shortcut of keeping the first reading fixed by
showing the merger also retains its two reference parameters. Use a
closed term K identifying all closed terms but separating a free b
from I. Store a delayed K I in a call, change just the hidden reference
to K b and delay this altered call in a second test. The hidden
change should be invisible on all closed assignments at the original
candidate, with a discrepancy at free b. Both negative results
would still leave the whole-set question about this candidate open.

## Stronger test by a finite guard

Can varying the first reading among implementations of the same
operational comparison suffice? Try to force the use of readings
that can tell apart two thunks with the same result at I. Allow an
arbitrary further normal guard with one free name that is true at
the candidate. A finite conjunction is expressible by an abstraction
with a fresh head. Test both directions at actual normalized probes.

Use the C006 term H and put k₀(b) I = H (ηb) by delaying the program
with ηb as an operand. Let P(a,b) = a k₀(b) I I. Put a *second*
thunk in the comparison. This time supply the perturbed hidden
reference H t in place of the reference k₀(b) I in the actual
computation of P(X,b), with t=b or ηb. Both versions at I agree for
closed B and differ for fresh b. Insert t as a parameter **after**
compilation, so that at a lambda-valued B both thunks themselves agree.
Wrap the two comparisons in the b-headed guard. Rigid B forces the
guard, while at X and fresh b the new comparison with ηb holds and
the one with b fails. Check whether the separating probes must violate
dependence on thunk evaluation even with an arbitrary extra identity
true at X.

## Result and further tests

[C074](../research/claims/C074.md) gives the merger and
[C075](../research/claims/C075.md) gives the exact reader. The
additional identity test compiled in Lean. Initially it showed that
if X were recoverable, no finite list of true identities, even with
the comparison law, could force the readings to depend only on the
value at I. The [single new identity](2026-12-14-point-colour.md)
actually forces this dependence on the required **abstractions**.
The earlier conditional obstruction has therefore been folded into
the full negative [C077](../research/claims/C077.md).
