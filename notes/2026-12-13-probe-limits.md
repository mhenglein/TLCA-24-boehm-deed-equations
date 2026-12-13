# A necessary probe at the identity

13 December 2026 · [issue 36](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/36).
This note targets a lower bound for Q003. It allows any rule on answer bits.

## Route and planned checks

Call a term rigid if it is not beta convertible to an abstraction. A term
has infinite order if for every d it is convertible to a term with d initial
lambdas. We seek a single closed, normal, eta-free argument stack taking
every second entry of finite order in the proposed finite list to a rigid
term. It must also work for nonnormalizing entries. Every longer stack
keeps the result rigid.

Strip as many lambdas as possible from such an entry. The remaining rigid
term either has a reduct with variable head, or stays rigid after every
substitution. To prove this, follow a reduction of the instance, allowing
a term with a free variable at its head to stand for anything. Bound
variables stay literal. A substitution can create an extra head contraction
only at a place already covered by a free variable head. The final lambda
can thus come only from an original lambda reduct or a free variable head.

Use k copies of a function with 2k unused arguments returning Δ = λx.x x,
then 2k+1 copies of Δ. Take k larger than every finite prefix and every
chosen variable-head argument count. The first block replaces every bound
head by that function and supplies fewer than 2k arguments to it. The
second block exhausts the remaining binders and applies Δ to Δ. The result
is rigid. If the body stays rigid under substitution the first block already
suffices. No bound is required on reduction length.

With a,b the first two inputs, let L be b applied to this stack. Use
H from C006, and let C,D be normal eta-free programs with a as identity
controller evaluating to H b and H (λz.b z) at a = I. Compare

    L a C = L I C             L a C = L I D.

When a = I and b is closed both hold. At I and fresh b only the first
holds by rigid cancellation. If a differs from I and L is rigid both
fail. If L absorbs both arguments both hold. This last case includes
a fixed point of K, a test that would escape a pure finite-order bound.
The final arguments are applications, so the prefix adds no eta redex.

Check empty lists and unused later binders. A sufficient list must
therefore include a changed first entry with a second entry of infinite
order. One must also exclude the wholly erasing case. This is necessary,
not sufficient. It does not settle arbitrary lists.

## Proof details and status

[Mask](../formal/FrontierResearch/ProbeLimits.lean#L33) relates a term
under d local binders to any replacement of subterms headed by variables
outside those binders. An instance is related at depth zero. Simulate
one parallel step of the replacement on the original, allowing an idle
step. Within a hidden subterm keep the original unchanged. Recurse under
a lambda with d increased by one. At a beta step either the operator was
hidden, in which case the entire application can be hidden, or both
operators are lambdas. In the latter case the related reducts remain
related after substituting related arguments. Indeed the free heads
keep free heads under the index shift, and a replaced bound variable
receives the related pair of arguments. This proves the induction even
for reduction inside arguments. If an instance converts to a lambda,
confluence gives a lambda reduct. Its related original reduct is either a
lambda or a term with free head. This proves the alternative used above.

After stripping d binders from a finite-order term, let its body with
a variable head have r arguments. Choosing k at least d+r suffices.
If that head was bound, the number of supplied arguments is r+k-d,
at most 2k. If free it remains rigid. Conversely an infinite-order term
retains infinite order after any stack. For one more argument, expose
d+1 lambdas for arbitrary d and substitute under the remaining d binders.
Thus [infiniteIff](../formal/FrontierResearch/ProbeLimits.lean#L271)
also gives the exact meaning of having no rigid continuation.

Compile an application f t as a f' (a t'), where primes denote recursive
compilation, and preserve variables and lambdas. Prepend one more a to
each finished program to form C and D. Every application in the compiled
body ends with an application. This blocks the eta redex even inside D.
Closure of H ensures that substituting the controller and b leaves H
unchanged. At a = I the compiled terms recover their source by beta.

More precisely the first original accepts exactly the beta class of I
among closed terms and the second accepts none. Since L at fresh b is
rigid, either equality would force the candidate to equal I. The rest
follows from the two different values of H and cancellation of L I.
With additional prefix binders the second slot remains a fresh variable.
The argument works with the normalized code by the tuple formula.

An earlier suggestion treated infinite-order terms as rigid. They always
have a lambda reduct, so the suggestion fails even for the fixed point
of K. Another suggested making one false equation true at every probe.
C012 rules this out if the list contains its separating tuple. The
two-equation formulation allows two false bits at that tuple. Also C010
does not by itself apply to clean inputs. Its abstraction case uses eta.
