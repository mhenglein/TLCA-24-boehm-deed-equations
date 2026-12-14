# Does the law itself prevent recovery?

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84)

## Target

Use acceptance and the guard of [C076](../research/claims/C076.md).
[The concrete failure](../research/claims/C077.md) uses a stored
reference inside one implementation. Try to remove it. Suppose a
closed X accepts (k,p) whenever k I =β p. If X rejects even one
(ηu,w), does X fail Point? The variables may be open. A proof would
exclude the coupled terminal in general. The converse for terms
accepting every pair of this shape is not proposed.

## Route

1. Allow the different references h I and P in the marked calls
   of C076 to have external free variables. Under n binders, leave
   the marker at n and shift external names above n. The marked
   arguments are opaque, so their free names are needed only in
   congruence and non-overlap. Thus for free z,

       k = λd.z d (d h d),    p = z I P,

   X accepts (k,p) iff h I =β P. One implication is the law. For
   the other, unequal references would give universal acceptance
   on (ηu,w) by the marked-head argument.
2. For a free b set T = H (ηb), T' = H b with H from C006. They
   differ but agree at every closed B. Make h a normal delay of T
   depending on b. With a fresh w and k as above, put

       L = X k w w             R = X k w (ηw).

   These are values at X of normal templates. At w = z I T they
   agree. At w = z I T' they differ. Turn their first agreement
   into an exposed value admitting an invisible alteration at b.
3. Interpolate the agreement. Lift the two reductions to the
   common reduct along substitution of z I T for w. That
   substitution never creates a redex at w since the head z is
   inert. Each side reduces, with w free, to an expression that
   produces the common reduct by replacing individual copies of
   w by z I U for possibly different reducts U of T. The w-free
   parts of the occurrence z I U cannot contain any replacement
   of w because U has no z.

   Traverse the two lifted expressions together. When both came
   from w leave w in place. When just one did, replace the entire
   z I U on the other side by z I S with S a new parameter. Keep
   ordinary constructors and recur below them. At S=T this gives
   L,R up to β. On inserting z I S for w the two sides coincide
   for **every** S. In particular if both alterations at S=T'
   left L and R individually unchanged, inserting z I T' for w
   would contradict step 2.
4. Choose one changed side. Abstract z,w in both the normal
   template and its alteration. This gives normal P(a,b) and an
   arbitrary term Q(b,t) with

       P(X,b) =β Q(b,ηb)      P(X,b) ≠β Q(b,b)
       Q(B,B) =β Q(B,ηB)      for every closed B.

   In Q take S=H t as an explicit parameter. Do not assume β
   equality of the two *compiled* delays on closed substitutions.
   Compile first, insert t afterward for sidewise equality when
   B converts to an abstraction.
5. Use the marked test again, with a normal delay of Q(b,t)
   in the first slot and z I P(a,b) in the second. Abstract z
   on each side. Insert this equality after the C076 identity
   under the usual b head. At X the equality for t=ηb holds and
   that for t=b fails by step 1. At rigid B satisfaction requires
   the identity. A reading different from X then makes both tests
   true. At X the two values agree on closed B so both are true
   by the law. At lambda-valued B the two equations agree side by
   side. Check the actual two encoded sets and transfer by C072.

## Risks

A lifted common reduct can place the two kinds of occurrence at
different depths. A bound variable may sit on the same spine as the
free marker. An interpretation that tests only its head without
tracking the depth would fail. A beta-invariant family of guesses
for U also needs a support bound to exclude hidden w. Check
non-overlap, scoping, under-binder substitution, equality of the
entire abstractions and normality after introducing the parameters.
No condition of normalization is imposed on X or on its outputs.

## Result

[C078](../research/claims/C078.md) supplies the lifting and
interpolation. [C079](../research/claims/C079.md) settles the
question affirmatively. The proof actually needs the hypothesis
only for abstraction-valued k. The two joins defining the positive
and negative tests use fixed open variables. The family of
compositions obtained by C072 is a candidate for a larger
effective test. No converse has been proved.
