# 14 December 2026 · Simultaneous laws with permuted data

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md) · base `13885d55d783563269df293cadf82d80e0a2a38e`

## Problem and plan

C186 treats a single curried neutral law. At each
fixed length, C174 and C177 reduce simultaneous
transfer to finding one quotient on live records.
The remaining task there is to quotient several
families of pairs, each with separate projections.
A quotient of the first pair is a rigid term. The
next pair need no longer have accessible projections.
Try keeping the full list of parameter choices as
features which permute along the generating edges.

1. Given an exact quotient for a finite group G
   acting on a table indexed by G, build a quotient
   for all edges whose feature vectors transform
   by G and allow parameter extraction. At each
   vector accumulate genuine edges by C074 and
   then quotient the entire table. Check malformed
   terms and repeated data.
2. Can we build the first quotient? Use C173 for
   cyclic actions and then a normal series. To
   avoid assuming solvability, look for an
   essential operation invariant under a faithful
   action of G. Fresh packets at every argument
   of this operation must survive at some argument
   of the other reading. For a moved position try
   reducing G to its point stabilizer, feeding it
   the coset data. Check that arbitrary repeats
   cannot invalidate reflection.
3. For the actual laws try obtaining the required
   invariant from C171 at high widths. A common
   set of header positions may list the parameters
   once each in arbitrary orders, with unrestricted
   neutral applications elsewhere. In the presence
   of repetitions, test a different construction.
   At each position retain that position and a
   table modulo permutations fixing it. Use the
   high-width operation only on the whole vector.
   Compare the resulting relation against direct
   graph reachability. The quotient must identify
   the specified edges without inferring any
   arbitrary unconditional permutation at X.

## Several changes of length

A harder test at direct calls allows simultaneous
changes of internal length. Push the finite merger
through one recursive command. For a fixed list
of parameter values the pairs are then ground
words on λ-terms. Can a command process one
letter at a time, quotienting by the desired
pairs and all common right extensions? Use a
finite tree of prefix states and keep a separate
additive invariant at every merger layer. A
fixed point equation alone does not establish
leastness of a recursively generated relation.

At infinite order store the resulting state
inside the command of C185. At finite order
try the reverse direction. Treat the length of
a peeled suffix as a unary word appended to a
single tuple symbol. A shift of the peeled
length becomes a right-congruence law on these
words. Keep the projected labels as a separate
cyclic list if the projection sequence is
eventually periodic. One short prefix with
pairwise distinct fields should force this.
Check whether erasure at the residual operator
invalidates the original normal comparisons
and whether paths crossing many levels can
still be read by C174.

## Outcome and limitations

[Orbit tests](../research/claims/C187.md) give
[one merger](../research/claims/C188.md) for
all conditional edges at permuted data. Even
when there are repeated labels, fixing one
coordinate in [C189](../research/claims/C189.md)
allows five positions. [C190](../research/claims/C190.md)
and [C191](../research/claims/C191.md) apply these
tests to actual equations.

The [right congruence](../research/claims/C192.md)
can be implemented with a finite raw merger that
mentions its own unopened command. At infinite
order all laws use the same one-letter update,
as shown in [C193](../research/claims/C193.md).
At finite order we first sought periodicity of
the projection sequence itself. It is forced
if a short k-list has distinct fields, since
each index then determines the one a block
later. With repetitions there is no such
deterministic inference.

Instead [C194](../research/claims/C194.md) chooses
a recurrent finite window and repeats the segment
between two visits. One cannot read every long
projection list literally using this substitute.
Subtract the minimum height of the actual walk.
At each surviving position the first crossing
below that height fixes the projection value
in both readings. Thus the periodic list suffices
at **all** comparison lengths. [C195](../research/claims/C195.md)
implements the resulting rigid head. The test
of this argument initially set the minimum at
two, before the first mismatch at index four.
The intended negative control found no mismatch.
Increasing the minimum to five permits a witness
among the discarded positions. The retained
positions always agreed in the tested range.

[C196](../research/claims/C196.md) gives a common
sufficient condition at both orders. An independent
route for a live header at infinite order used a
cyclic quotient of shifted observations. Iterating
the law on independent names requires care when
some names are tied. The final proof uses a single
command identifying successive observations by
forward application, so no global period of those
observations is used.

The [review](../reviews/point-orbits.md) records
the ordinary scope and [finite tests](../tests/test_point_orbits.py).
Individual recovery is still **open**. Even at
one fixed tuple length, when there is no common
header, separate projections for each law do
not give an invariant finite vector by this proof.

There is a concrete limit. At the three-field
system in [C197](../research/claims/C197.md) a
finite orbit would give a cycle of programs
normalizing on independent fields. Summing their
binder counts rules out **every** finite projected
action with the required extractions. The
variable ordering r,t,s in the second packed
argument avoids an unintended extra η-redex.
Check next whether a reader for that system
can avoid the need for finite projected data.
