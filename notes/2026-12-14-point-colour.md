# Can a single guard force the first reading?

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `1944ae2b9d79e2ce7aeb0de54153ab7e0a2dabb3`

The [coupled test](2026-12-14-point-coupled.md) leaves one loophole.
At the proposed X a separating closed probe could change its first
reading to a Y distinguishing thunks with the same result at I.
Try the following **single additional identity** in a. Let h be a
normal delay of the closed literal X. For fresh z put

    k(z) = λd.z d (d h d)                p(z,a) = z I a.

Require a to accept k(z),p(z,a), abstracting z. The identity is
normal, and true at X by k(z) I =β z I X. Now if Y ≠β X, the two
kinds of z calls in the identity at Y are recognizably different,
even after any amount of β-reduction. The first has arguments r,s
with s =β r h r, the second I,Y up to β. Overlap would give Y =β X.

## End-to-end check

Relate coloured expressions to arbitrary interpretations, replacing
z r s of the first kind by u applied to the interpretation of r and
the second kind by v. Keep r as a marked subterm. Leave s opaque.
Use de Bruijn depth n for z. All ordinary variables in the parse must
be different from the marker. Track renaming and substitution of
bound variables, including under lambdas. Parallel contraction may
duplicate or discard entire calls but cannot split their heads.
Show that each reduct still admits a parse with a β-equal interpretation.
Show that the interpretation is unique on common reducts, even if
a reduct of s contains other calls. Only the first two arguments
of a marked head are read. Additional applications parse normally.

At the guard identity choose u to be an arbitrary closed abstraction
and v an arbitrary closed datum. A common reduct thus forces acceptance
of any such pair by Y. The interpreted k is ηu, β-equal to u. Use
the two delayed tests from the previous note at every closed row.
At rigid B the guard forces either Y =β X, where the values at I
suffice, or universal acceptance of the two delays. Lambda-valued B
still gives side-by-side equality. At X with b free the bits differ.
This would prove nonrecovery for this concrete reader on arbitrary
probes and every common arity at least two, using C072.

Test also a general statement with an arbitrary normal expression
in place of the literal a in p(z,a). Determine what can be concluded
if a closed candidate merely obeys the comparison at k I =β p. Any
further use for the complexity gap must check the positive case
on every normal input pair, including malformed programs.

## First result

[C076](../research/claims/C076.md) proves the guard equivalence
including the converse, using independent **open** names for u,w.
[C077](../research/claims/C077.md) proves failure against all closed
probes for the actual coupled candidate. Both replays passed.
The [next attempt](2026-12-14-point-interpolation.md) asks whether
a common reduct can replace analysis of its particular implementation.
