# Universal guards for the individual lower bound

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · local base `55d0c60124a8641166476d31d9b9cd905d02ae67`

## Target

Reduce finiteness of every c.e. column to recovery of the bit at X.
Work at arity two using the first variable a and the tail b. The
[arity argument](2026-12-14-point-arity.md) explains the general
case. X must work for all normal pairs in the positive case, using
only β. False starts below are attempts at this reduction.

## Why a guard would help

Let G₀(a),G₁(a) be arbitrary β-normal terms that agree at X. For
every closed A satisfying the guard, suppose normal terms U(a,b)
and V(a,b) agree for every closed B. Suppose they disagree at X with
b fresh but agree after replacing b by ηb with b still fresh.
Here ηb = λz.b z. Substituting ηb into normal syntax and contracting
its head applications gives normal syntax again. Use the two equations

    b G₀(a) U(a,t) = b G₁(a) V(a,t)        for t = b and t = ηb.

Both sides can vary. At any closed row with B convertible to a
lambda, the equations agree pointwise by β. At a rigid B either
equation forces the guard by cancellation. Given the guard both
equations hold. The original bits at X differ. One may pack any
finite list of guards under a fresh bound head, including laws
quantifying over arbitrary terms by abstraction.

This is a sufficient condition for failure. It does not assert that
every failure takes this form. In particular the η premise is real.

## Partial design for a column

Attempt a state s carrying a program counter, a column, a position
and a delayed value k. Use a normal tuple with a bound head. Let
X(s,p,y) have a rigid constructor retaining s and p and an equality
test on y depending on those two parameters. The desired guard is a
finite list of normal equations on A with two kinds of rule.

* A legal step s→s' propagates equality of p and ηp in the test at
  s' back to s. One way to express this is to identify the two
  entries at s separately with entries containing the two results
  at s' under the same constructor. Thus if the two latter results
  agree, so do the former. The state constructors and their arguments
  must occur as normal syntax in the guard.
* At a terminal, the two entries agree at p=k I. Put both occurrences
  of k I in the rule with k a bound variable. The equality of the
  abstractions then supplies the equation at every k, even when the
  instance is no longer normal. An initial state for each column would
  reach an increasing initial segment of all closed values when that
  column grows. If it is infinite, this would force agreement on every
  closed B. A separate proof would still be needed at fresh b.

One possible implementation uses private intermediate labels in a
quotient. A label for the raw state matches the label for a constructor
rebuilt from the projections only on a legal transition. This sketch
would require a parameterized version of C070. The gate of C070 as
stated closes its sample trees. It does not provide such open labels
automatically.

Even if this propagation works, it controls only selected states.
Every intermediate, malformed or terminal call is available to a
normal input. The following obstructions therefore come first.

## Obstruction from an uncoupled evaluation law

Test the following specific variant, independently of any column
construction. Let V(a,k) and W(a,k,y) be normal templates with

    V(X,k) =β W(X,k,k I)
    V(X,k) =β W(X,k,y)   only if   y =β k I.

The first equation is required at a free k. The second must at least
apply at the actual open instances below. These assumptions concern the
original candidate. The argument also needs the substitutions below to
remain representable by normal syntax, including the two sides of the
abstract guard. In particular this is so for the spines
V(a,k) = a L k and W(a,k,y) = a R k y with closed normal L,R.
Here the notation k I denotes an application. It does not assume a
normal result.

Let H be the C006 term. Use the C046 compiler to make a normal thunk
D(M) with D(M) I =β M for arbitrary M, permitting a,b free. Put

    k₀ = D(H (ηb))                    U(a,b) = V(a,k₀)
    q(a,b,t) = W(a,k₀,H t)           k₁(a,b,t) = D(q(a,b,t)).

The subterm H t is never required as a normal literal. In the second
thunk it occurs within the delayed computation. Compare

    b G₀(a) V(a,k₁(a,b,t)) = b G₁(a) W(a,k₁(a,b,t),U(a,b))

for t=b and t=ηb. Take G₀,G₁ to be λk.V(a,k) and λk.W(a,k,k I).
At every closed row with the guard, the first use of the law gives
U=q by C006. Its second use gives the equation. At X the equality
with ηb holds. The one with b would imply U=q(a,b,b), then
H (ηb) =β H b, a contradiction. Thus the uncoupled law already loses
a bit before any machine step. Check the exact spine example in Lean,
using actual normalized deeds. The case of a coupled terminal testing
p=k I only inside a simultaneous comparison of p with ηp remains open.

## Additional failure modes

* Exposing an ordinary identity result through any neutral source
  expression already fails by substitution of that expression for
  the first variable in C005. The more general arity argument handles
  any closed value with known failure.
* A fresh private marker in a surrogate can change true comparisons
  against hardcoded source syntax. A normal thunk can compute the
  entire old value P(X) at I even though the input syntax is normal.
  Changing P(X) to P(Y) must be justified at that comparison as well.
* A C070 command with closed samples can itself have an invisible
  perturbation. Suppose one left sample is an injectively wrapped K I
  where K identifies all closed terms and separates a free b from I.
  Unfold F through that sample and replace its data by the same
  wrapper on K b. The result is equal on every closed substitution
  for b. To separate it before substitution, count just the β-class
  of that modified datum. It has no closed representative by
  injectivity and substitution. Every stream edge has weight zero
  under this test. Restoration and uniqueness from C070 separate
  the modified history from the initial one. Thus requiring provenance
  of one emitted value alone does not justify reflection by a row
  that sees a thunk only through its evaluation at I. This observation
  places a condition on such a family of rows. It does not rule out
  a different family observing the thunks themselves.

**Decisive question.** Can the coupled terminal be implemented so that
arbitrary normal calls, including those under binders, admit closed
separating rows in the finite case? A positive proof for the initial
calls only would leave the reduction incomplete.

### Formalization route for the obstruction

Prove the obstruction for arbitrary syntactic operators V,W that
commute with substitution, preserve β in their arguments and yield
scoped normal results on a neutral first name with normal data.
This covers the spine example. Construct k₁ directly by applying
W below a fresh binder to the weakened a, the weakened k₀ and
d (delay H) d t. The last expression is neutral with d free.
Supplying I to d returns H t. This avoids assuming a normal syntax
representative for H t itself. Check the binary case and use arity
transfer for arbitrary additional slots. Test on a reader that keeps
the raw thunk as well as comparing its result.

## Checked scope and remaining question

[C073](../research/claims/C073.md) and its [review](../reviews/point-guard.md)
use the full biconditional on **all** k,y, with exact substitution
compatibility and scoped normality of the two templates. The explicit
instance keeps the raw k by taking V(a,k) = a k I and W(a,k,y) =
a k (λz.y) for fresh z. The earlier spine example specifies a shape
of template only. For those spines the generic result requires the
same universal biconditional. The informal weakening to selected
instances and the modified-history argument are not formal claims.
The coupled terminal, where the data field occurs in both arms of
the comparison, remains the next test.
