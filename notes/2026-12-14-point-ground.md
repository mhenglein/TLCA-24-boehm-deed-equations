# Ground identities, changed first readings and finite columns

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `2def406231857567aec8a9ef084eca52f99e513c`

## Two questions

1. Can a single closed row at another reader reflect **all**
   equalities back to a given abstraction-valued X on normal
   syntax, and meanwhile preserve all comparisons X U = X V at
   that scope? U,V can contain the free tails. Ground here means
   that any local variables of U,V are bound inside them. A
   further binder around both calls may require an open identity
   at a new variable and is outside this preservation claim.
2. What is the complexity of recovery when only probes reading
   the given X up to β in the first slot are allowed? Test on
   candidates already admitting one exact unrestricted deed.
   [C071](../research/claims/C071.md) supplies a single example.
   This question tracks a proposed hardness method and is separate
   from [the individual problem](../research/claims/C067.md).

## Plan for a closed row

Parse as in C071 into atoms, abstractions, ordinary applications
with non-abstraction operators and unary nodes. Mark a consumed
first argument by a node. Expand the bare first parameter once,
justified at X by ηX =β X. Interpret a node on t as X t in the
original and as Ω I (H t) on the new side. Use distinct rigid tags
for the tails and variables for the locals. Sample **every pair**
of forms whose two node values agree at X, translated using the
tags and the eventual H. The templates use the gate of C070.
A finite check of a β-join at X permits enumeration without
assuming decidability of the converse.

Preservation on ground nodes is by the sample overlap. For
reflection, the bare kernel statement of C070 is insufficient.
A comparison between arbitrary large sampled values could itself
depend on the new reader. Use instead the proof technique of C026
with a weight for the **original** meaning of each term. Every
term has a unique weight representing its original β-class.
Applications, abstractions and inert tags admit a syntax-directed
parse. The fixed tag Ω I at a node cannot be any ordinary term
of the presentation. The history at the node gives its weight.

At a local depth d, every sample contributes the β-class of its
original node shifted over d binders. A history F has the weight
of its stored term after applying X, plus the remaining history.
The G command for the next sample owes exactly the same weight.
Prove uniqueness, restoration at arbitrary parallel steps and
preservation at zero-cost steps. Check the atom interpretation
and shifts when a sampled free tail is used below a new binder.
Compare actual normalized probe bits by the table decoder.

Next specialize X itself to the reader of C070 with any stream
of closed pairs and no additional identifications. If two different
arguments have the same node value, both have closed representatives.
A parsed form having such a representative has no free variables.
Check this by comparing the form to a rigidly tagged copy.
Consequently even under binders all its nontrivial identities
occur among the ground samples. This would give one exact deed.

## Plan for the hardness test

An independent approach proposed retaining raw fields and merging a
conditional pair on a c.e. relation between column and datum. Try a
simpler unary reader. Use samples against I consisting of

    λx₁ … xₙ z. z B

for the first k terms B in a fixed enumeration of all closed terms
as soon as the n-th c.e. column has acquired k distinct elements.
Also sample I. Include all classes by β-conversion. An infinite
column identifies that shape with I at all closed B, yet leaves
fresh b separate. This loses one bit at every row with the prescribed
first reading. Use exact arity m ≥ 2, checking the residual under
all its binders.

If every column is finite, a fixed form matches only finitely many
of these classes because its leading lambda count is invariant under
tagging. At every increasing batch of tail tags, show inductively
that a form using a tail has pairwise distinct values past a bound.
At a node a fixed finite list can then be avoided. Show that each
pair of forms agrees at all sufficiently late batches exactly when
it agrees with the tails free. This would validate the positive case
against arbitrary inputs. Use the standard Π⁰₃-complete property of
having only finite columns, with its reduction proved explicitly.
Keep this membership test separate from the parameterized reader
construction, and test the first slot condition on actual closed
probes, not unrestricted closed rows alone.

## Other barrier to check

A different idea tried to place an invisible perturbation at a
single target T. Suppose some U(b) equals T at every closed B but
differs at free b. Fix a closed operator K identifying all closed
terms and separating free b, as in C070. Then it is necessary that
there be such a nonconstant U with U(K I)=T. Is it sufficient?
Try U(K b), using persistence of free b in every reduct of K b and
rigidity of K b. A join with T would have to erase all copies and
would therefore imply U(b)=T. This would give a Σ⁰₂ test, too weak
to encode infinitude of one column. This idea is an independent
sketch and is not used in the argument above.

## Outcome

[C082](../research/claims/C082.md) proves the transfer with a
finite preservation list. An arbitrary represented stream also
works. [C083](../research/claims/C083.md) settles the specialization
to readers with only closed identifications. The ordinary enumeration
argument there supplies the extra premise of the single-deed result.
[C084](../research/claims/C084.md) proves Π⁰₃-completeness with
prescribed first reading, using bounded primitive recursive stages
rather than assuming given codes for c.e. columns. Every candidate
in that reduction is recoverable in the original problem. Thus this
particular hardness method fails for the target. The unbounded
column control uses b as the free last variable and checks the exact
first reading modulo β. The key question for the target is whether
jointly bound variables can force identifications beyond this model.
