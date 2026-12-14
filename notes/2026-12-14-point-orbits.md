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
