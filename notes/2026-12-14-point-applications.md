# Independence of applications in a positive law

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84)

Target. For a closed X satisfying [Simple](../research/claims/C080.md)
let D be a β-normal equation with a for X and data positions pᵢ.
Does truth at pᵢ = tᵢ, distinct trees made of variable leaves and
application only, imply truth at independent pᵢ = ηuᵢ? The data
positions are never operators. In particular consider z z, z (y z),
(z y) z and z together. The free names of the trees do not occur
separately in D, though one of the trees may be such a name.
Repeated uses of a tree must get the same replacement.

## Proposed route

A call z y is unselected in [C085](../research/claims/C085.md).
A one-variable trick aimed at i j would substitute
λd.c d (d I) at i and split j. When i = j this requires tracking
the different number of extra arguments. Try the following
simultaneous method instead.

1. Prove one step assuming truth at every assignment of abstractions
   to the leaves. Choose m larger than every leaf index. For
   the m projections [i] use the normal assignments

       Kᵢ = λd.c d (d I) [i].

   Normalize a leaf to Kᵢ and an application i T to
   c T′ (T′ I) [i] with T′ the normalized image. If T = j
   contract Kⱼ I to c I I [j]. For a compound operator just
   translate its two subtrees and apply. Verify normality, even
   where such a compound is itself applied to I. Avoid introducing
   a reduction under a binder in D by the data restriction.
2. Apply C085 at c. In Kᵢ the d is bound outside the argument d.
   Every translated tree has external head c even when the tree
   was a leaf. Check that exactly the inserted c I I [j] calls
   are selected. Set the new head w to λx y.s.
3. Read c M N as c M′ for readable M,N and c M (s J) as s J′
   for readable M,J. Bare c,s and their ordinary one-argument
   applications cannot be read. Prove disjointness, closure under
   substitution of readable terms for ordinary names and stability
   through arbitrary β-joins. It is essential that s J itself
   have no ordinary reading. Verify that this extension of the
   C085 calculation leaves all its existing conclusions unchanged.
4. The leaves now give λd.c d [i]. At an adjacent pair of
   leaves i j the reading gives s [j] [i]. Use tables for c
   and s to realize arbitrary abstractions at old leaves and
   fresh replacements for each ordered pair. The same index
   means the same entry at every occurrence. Check the argument
   order and the η law only for abstractions. Iterate on the
   height of the forest. Expanding each new name to its pair
   recovers the old tree, hence the final leaves are distinct.
5. Compare with the [open converse](../research/questions/Q008.md).
   This question includes terms with lambdas, occurrences of a
   and locally bound names in operator positions. The proposed
   argument uses no assumptions about their interpretation as
   applications of the trees.

Prove the reduction on normal equations and the critical reading
in Lean. Seek independent review of the iteration, including
the case of no applications and shared proper subtrees. A failed
extension to arbitrary terms would leave the converse open.

## Result and maximal trees

[C086](../research/claims/C086.md) proves the proposed implication
including iteration in Lean. [C087](../research/claims/C087.md)
shows why replacing all the terms by independent bare names fails.
Both implications refer to β-conversion.

The following extension is ordinary. Call a tree maximal in the
given list if it is no proper subtree of any listed tree. Maximal
trees may receive arbitrary values, and their slots may be used
as operators in D. Nonmaximal trees must still have data slots
and receive abstraction values. To prove this, it suffices to
obtain independent fresh bare names for the maximal trees and
η-expansions of fresh names for the others, followed by substitution.

Before the first step turn each maximal singleton into an external
parameter. Its name occurs nowhere else in the forest apart from
copies of that same singleton. Abstract these parameters on both
sides. At any step all remaining maximal slots that may occur as
operators contain compound trees, whose images are neutral. Thus
the side used in C085 stays normal. The rest of the reading proof
is unchanged. Whenever a maximal tree becomes a singleton, it
arose by collapsing a pair and the s table can supply a bare name
for that pair. The new label cannot occur in another different
tree, since expansion would give the original maximal tree as
a proper subtree there. Set this label aside as another external
parameter before the next step. The other table entries are
still free to realize arbitrary abstraction values. This proves
the assertion by decreasing height. In particular an antichain
of distinct trees can be assigned unrelated arbitrary values.

For nonmaximal slots a blanket allowance of operator use would
admit the tautology p q = r at x,y,x y. The conclusion fails
even at independent abstractions. For a different boundary,
the equation p = λx.q holds at λx.y,y. The first tree has an
abstraction, and the conclusion of C086 fails. The next
question is how to treat a free call depending on a term with
a locally bound name or a candidate head while retaining such
unavoidable structure.
