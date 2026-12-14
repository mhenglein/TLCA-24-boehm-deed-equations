# 14 December 2026 · Independent tests on all hidden stream entries

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md)

## Problem and discarded approaches

Can the single rigid output of a closed operation on
two arbitrary open programs u,v support tests for the
individual comparisons u nᵢ =β v nᵢ at **all** Scott
numerals? Each test must receive the output alone.
[C119](../research/claims/C119.md) expresses the existential
comparison with both programs supplied to the observer.
[C123](../research/claims/C123.md) tests a bounded list
independently by using finitely many disjoint cycles.

* A single context J admits only a divisibility pattern
  of return lengths by cancellation. Under successive
  substitutions positive least periods divide their
  predecessors and eventually stabilize. This cannot
  encode a strictly increasing chain of test profiles.
* Testing a whole finite prefix against an enumerated
  list of closed targets would miss the requirement
  on arbitrary hidden open entries. The observer must
  work even if **none** has a closed representative.
* One might try to encode infinitely many shifts as
  roots Bᵢ(t) = Bᵢ₊₁(Bᵢ₊₁(t)) on a single path.
  In a presentation advancing a counter at each level,
  comparison of the terminal command forces the same
  number of advances. Then the extra length on the
  path cannot disappear. Try a branching presentation.

## Proposed construction and checks

Use addition modulo two on each coordinate. Write
Gₘ for the bit vectors supported at 0,…,m, eᵢ for
a unit coordinate and σ_g for translation of an array
by g. Use J=Ω I and a family of protected commands
Qₘ carrying a vector indexed by Gₘ. Set

    Q₀(x₀,x₁) → J Q₀(x₁,x₀)
    Qₘ₊₁(v)   → Qₘ( (Qₘ₊₁(σ_{g+eₘ₊₁} v))_{g∈Gₘ} ).

Define T₀(x)=J x and Tₘ₊₁(x)=Qₘ((T_g x)_{g∈Gₘ}),
where T_g is a composition over the set bits.
Prove Tᵢ Qₘ(v) =β Qₘ(σ_{eᵢ}v) for i≤m.
For the new bit use the definition of Qₘ₊₁ after
shifting. Do not assume commutation on arbitrary x.

Let ρ_g exchange the entries of pair j when bit j is
set. Let Yₘ(u,v,q) store u,v and m+1 ordered pairs.
It advances to Qₘ of the Yₘ₊₁ states with q exchanged
by ρ_g and the new forward pair u nₘ₊₁,v nₘ₊₁ appended.
Tᵢ should exchange pair i for i≤m. Also Yₘ should equal
the next state with the new pair **reversed**, by the
Tₘ₊₁ action. Hence the initial Y₀ with the first pair
forward makes every test available. Check i=0 and i>0.

For reflection restore a finite tree with J unary
nodes, Qₘ nodes with their entire finite lists, and
waiting Y leaves. Give a J step weight e₀ and the
branch g of Qₘ weight g+eₘ₊₁. Complete the pair sequence
at a Y leaf using reversed pairs from u,v after m.
Read u,v and the sequence acted on by the sum of
the weights along any path to a leaf. Check that each
transition and each reduction in a data field preserves
the reading modulo β. Use the budget of C025 to
force a common restored tree at a join. Need literal
Scott fields and **finite uniform** control for all
sizes. For zero-cost program execution use a spare
dummy binder on every controller abstraction and
an extra final I on each controller application,
leaving raw arguments passive and untranslated.
Keep waiting gates distinct from any administrative
redexes and from J. Check rigidity separately.

Apply this to the child tests of [C125](../research/claims/C125.md)
for countably many states. Use u i, v i returning
payloads that include the input data and merged control
as well as the two labelled test fields for state i.
Invariance when the control changes must hold even
at **free** i, since the whole programs are retained.
Check uniform generation of Tᵢ by a closed program on
Scott codes, finite witnessing, and exact equations.
This is an implementation question for Q008. It
does not by itself give the unrestricted complexity.

## Simpler implementation selected for verification

Count dimensions instead. Level n has n bits from 0 to n−1.
Take Q₀(x) → J x and start at Y₀ with an empty entry.
Use the same successor rules, with the next coordinate
now n itself. A level-n vector is a complete binary tree
of depth n, splitting the highest bit first. Rather than
store pairs at Yₙ, store all 2ⁿ choices of one term
from each pair in vectors f. Append the chosen entry
to a tuple at each step. Thus the new vector in branch
g of Yₙ has h-entry

    [f(h+g truncated to n bits), if hₙ then v n else u n].

The initial empty entry can be I. For a single coordinate
i track the two β-classes of its two possible entries
on all paths, using reversed future pairs before reaching
that coordinate. Track both programs as well. Restore
the whole tree after one broad step and show uniqueness
by reading one path. Check unconditional realization by
extending the existing narrow-path controller language
with raw payloads. Raw application builds syntax, with
no contraction involving a payload. In particular a
public sample is an actual application to a Scott numeral.
Generate the actions on n bits simultaneously by recursion

    B₀(g,x)     = x
    Tₙ(x)       = Qₙ(h ↦ Bₙ(h,x))
    Bₙ₊₁(g,x)   = if gₙ then Tₙ(Bₙ(g,x)) else Bₙ(g,x).

This gives a uniform tester from a numeral and one output.
Check that agreement at one index is equivalent to its
return test, regardless of reductions inside any other
sample. Finally test whether arbitrary contexts on the
output have strictly more power than finite positive
evidence of these returns, for private free program heads.

## Further route from normal presentations

Study the equalities of β-normal syntax over finitely
many distinguished rigid terms, before specializing
to the first letter X of an input. Each true equality
can be compared by cancelling applications and binders
until one side is a distinguished term. Take a single
minimum-height presentation by a compound per term,
when one exists, and all equalities of the terms
themselves. Check by descent on the maximum height
that these equations imply all the remaining ones.
A second application tests row selection. Count a
row as interfering if its private tag occurs in any
normal presentation of a distinguished term. Choose
one interfering row for each term, if any, using
disjoint tags indecomposable by rigid application.
Compare any further presentation to the chosen one
and descend to a shorter occurrence of that row's
tag. Try to get just one exceptional row per rigid
term, and specialize to all closed rigid X. This is
the opposite extreme from the active X in C131.
For a strict test of the normality restriction take
successive substitutions on a C130 output adding
one successful coordinate at a time.
