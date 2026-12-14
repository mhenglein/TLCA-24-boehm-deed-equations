# Exact independence tests with prescribed expansion depths

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `402a12ded5d5be54051cbcc12f0bc1cbefde1bcb`

## Target

Test a single neutral normal T(x₁,…,x_g) supplied to a
parameter p of a normal law D(a,x₁,…,x_g,p) with all
xᵢ and p passive. Give each xᵢ width rᵢ≥0. Let d be the
deficit of the head of T, its width minus its number of
arguments, floored at zero. Write ηʳu = λz₁…z_r.u z₁…z_r.
With β alone, ask whether for every D and every Simple X,

    D(X,x,T)   implies   D(X,(η^rᵢ uᵢ)ᵢ,η^d w).

Also ask for the same condition at all recoverable X.
Try allowing all uses in D that satisfy a suitable typing
rule below. In particular any use of p should be permitted
when d=0 and the other parameters are passive.

## Criterion and route to a proof

Extend small S and general G of [C088](../research/claims/C088.md)
by W₀=S and Wᵣ taking r small inputs to a small output.
S ⊆ W₁ ⊆ W₂ ⊆ … ⊆ G. Use this structural test on normal
forms. In G mode, leading binders are small. In S mode they
are general. A head of width r accepts small children up
to r, then general ones. A general-only head takes all
children small. In S mode the head must have finite width
and at least that many arguments. In G mode it can be
partial. Classify T in G mode at xᵢ:W_{rᵢ}. The proposed
answer is yes exactly on **failure**. Allow D in G mode
at a:S, xᵢ:W_{rᵢ}, p:W_d.

Use the P_h from [the earlier probe plan](2026-12-14-point-extensionality.md),
with N larger than the sizes plus the largest width.
For rᵢ>0 give xᵢ a special abstraction Kᵢ with rᵢ binders
using an external qᵢ, returning

    qᵢ d₁ (d₁ P_H^N) … d_r (d_r P_H^N).

Width zero simply gives qᵢ. Check by simultaneous
normalization that a selected v-call occurs precisely
on failure of the corresponding type test. Since T is
neutral, its normalized instance is a partial q-spine
with any unfilled slots under the remaining binders.
Separate the completed prefix as a normal neutral packet.
Every selected occurrence lies inside the packet, because
the trailing binders test only their own variable.
For D use the packet as the head of a fresh template of
width d giving the trailing fields. Its normal form has
no selected occurrences outside that packet. Split v by
[C085](../research/claims/C085.md) and restore the packet
to an independent variable by lifting an equality through
the substitution. Fresh s occurs only in the packet, so
two marks meeting there coincide, even under binders.
Remove the extra fields by projection to get the stated
expansions. Check several packets for possible overlaps
before any extension to a list.

## Sharpness

For each success use a saturated node of the form

    J [x₁,…,x_g,p,C(A,B,I,L,t)]

where A=B iff some xᵢ exposes rᵢ+1 lambdas or T(x)=p.
Use the exact merger of [C074](../research/claims/C074.md),
as in [C087](../research/claims/C087.md). The negative test
uses η^rᵢ uᵢ at every parameter, all of order exactly rᵢ.
The equation compares the node bodies at t=I,L.

Reflect under tags by induction on just one display rank.
In the only difficult case, every xᵢ display has at most
rᵢ initial lambdas. Hence it actually has type W_{rᵢ},
by assigning small to all those binders and observing
that the remaining neutral body has small head. Evaluate
T symbolically on displays, treating saturated nodes as
opaque small constructors accepting general arguments.
Prove strong normalization using the double orthogonal
construction on strongly normalizing terms and arbitrary
finite argument lists. The resulting display may be
large. Compare **p** to it by the induction hypothesis on
the p-side only. For a single candidate working across
all tests try a numerical gate and visible tuple of all
parameters. The gate can be an exact membership test for
Church numerals using C070. The tuple condition compares
the argument with the tuple of its projections. Check it
by independence of the tuple binder in each visible field.
Test whether the term T may also use a as a small name.

## Dependence on the candidate

A different route for T=k Z(a,x) with k of width one
uses the erasure reading from C102. Here an altered
test might lose its only selected calls under X.
Try repairing Z to a small template by replacing whole
general spines at immediate S-head failures with a fresh
marker. In the normalized test read surviving general
probes as variables across fresh eta-expansions, using
the test fields to detect the designated repairs.
Conclude that a failed separation forces the repaired
value to equal the instantiated Z. Check scope and
retention of the marker under all local substitutions.
This proposal is separate from the uniform question.

## Towards an exact procedure for several arguments

Take a finite list of tuples of neutral normal forms on
external names x alone. For each tuple T ask for the
consequences, at recoverable X or Simple X, of a β-normal
law D(a,p₁,…,pₘ) with passive p, true at the indicated
substitutions p=T. An x can occur directly as a member of
T. For the conclusion prescribe a literal order bound rᵢ
for each slot and ask whether the identity is forced at
independent η^{rᵢ}uᵢ. Try a stronger test on any other normal
tuple by determining its order and satisfying equations.

Keep a finite collection of descriptions. A description
chooses certain slots F as free, with a lower bound wⱼ on
their orders. Every other slot is the value of a neutral
normal expression on those free slots. This includes aliases.
All slots remain visible.

* First replace irreducible packets in each input tuple.
  Process distinct members by increasing size. Mark a term
  when it has an occurrence of an external name outside all
  marked smaller packets. Otherwise write it as a neutral
  expression in the marked packets, using all maximal
  occurrences. Lifting through substitution works because
  each marked packet has a private occurrence, so any mark
  in one reading is contained in a mark of the other. The
  converse gives coincidence. This gives the initial free
  slots with widths zero.
* Raise the lower bounds of the free slots arbitrarily,
  within their prescribed limits. Include the option of
  staying at the current widths. Expand the free letters
  of each dependent expression to these widths and
  β-normalize. Strip only the binders and trailing variables
  added at the root. The remaining neutral core C has a
  deficit d, determined by the free head and argument
  count. Process distinct cores in increasing size. After
  replacing all maximal occurrences of earlier marked
  cores by their new variables of width d, mark a core
  if the result fails G. Marking frees one new slot at
  its deficit. Equal cores give the same slot. Other
  slots are expressed by their cut cores. The new
  description contains all old assignments in which the
  free names expose the raised widths, by expansion.
  Stop a branch if any width exceeds its limit.
* For soundness render the original neutral expressions
  using K_j and the ordinary probes, then split v. The raw
  packet for C is the initial segment of the expanded q-spine,
  stopping before any pair of fields for missing arguments.
  Verify that marked cores have a private s outside all
  smaller marked packets. The expression with earlier cuts
  fails G, so its render has an s. Substitution of the smaller
  rendered packets for the corresponding new heads restores
  the raw expression. No other smaller packet can cover
  that s. Prove this last point by following q occurrences
  in data fields and test fields. An external q only arises
  at its original free head. New arguments from testing are
  positive probes (reserve H above all sizes) with a fresh
  c in their bodies, or fresh local binders used to complete K.
  Project out the test fields in any ordinary rendering at
  a q head. A matched packet requires all its supplied data
  fields to be the corresponding expanded cores' arguments,
  free of any new local or c. Thus it comes from an actual
  occurrence. Apply simultaneous lifting through private
  positions and project each q.
* Each new description expresses every dependent slot
  by a G expression on its free slots at the indicated
  widths. Iterate growth in F and widths. Include every
  description in a disjunction together with a guard for
  any slot exceeding its prescribed order. Implement the
  test by C074. For reflection on displays satisfying it,
  move to a description where all free slots have their
  actual widths. If some free slot exposes more, a successor
  can still be taken, since order lower bounds and every
  previous equality hold at this instance. At the actual
  widths use typed symbolic normalization and comparison
  against the dependent slot of lower rank.
* Thus if no description frees all slots, the disjunction
  gives a recoverable counterexample at independent expansions.
  Check the stronger version for arbitrary target tuples,
  and construct separating rows for the actual encoded
  equations when the law itself is forced.

One full expansion at the largest widths need not suffice.
For example the two calls k (λz.z y) and k (λz.z (ηy)) can
both split at k of width one with y still free. Expanding
y first gives coincident arguments. Widths should therefore
be raised in every possible order.

## Application to the individual problem

For the sharp test use a candidate of arity m+1, on
m data slots and one last control. A finite nonempty
system of open equations

    a T₁ … T_m I  =  a T₁ … T_m L,     L = λw.I

where all Tᵢ are neutral and normal on parameter names,
forces **at least m+1 lambdas** at any solution. A rigid
body at an earlier argument would remain rigid under
neutral normal substitutions. Thus parse all terms as
m+1-ary node displays, padding missing arguments by
abstraction. Bound R by the number of leading lambdas
in every subdisplay of the required conclusions.
Use the complete set of descriptions up to that bound
for the reader's disjunctive guard.

Try reflection from the tagged reader to an arbitrary
Simple solution by induction on the rank of the first
display only. At a true guard with no overflow use a
description with every free slot at the actual order.
Normalize the corresponding typed expressions with
opaque constructors. Each comparison has a proper
dependent slot as its first side. Transfer the guard
to the arbitrary solution, using its open law there.
Check separately the reader's own exact row even for
displays above the bound. This should decide all common
normal consequences at Simple solutions, and therefore
at recoverable ones. For the encoded application pack
the equations as λ-abstractions under the last name b.
Prove the positive equation cannot be the true member
of a loss against **any** false comparison at a Simple
candidate. Keep this separate from unrestricted inclusion
against all possible assignments.

## Outcome and checks

[C115](../research/claims/C115.md) proves separation,
[C116](../research/claims/C116.md) gives the propagation
procedure and [C117](../research/claims/C117.md) proves
sharpness. [C118](../research/claims/C118.md) answers the
question on genuine equations for the specified positives.
These are ordinary proofs. The width test extends the
small/general fragment of [C088](../research/claims/C088.md).
The induction on the size of just one display comes from
the checked [reflection](../formal/FrontierResearch/Hierarchy/PointReflect.lean#L46)
in C097. The guarded comparison uses [C074](../research/claims/C074.md).
The earlier typed programs alone need not suffice.

The [procedure](../experiments/point_widths.py) provides
three queries. Supply nonempty premises as pairs of scope
and tuple, with each tuple in the same slot order. Entries
use the de Bruijn syntax of
[the root test](../experiments/point_syntax.py). The number
0 as an index is the last parameter before stripping a
prefix. The membership tests are on the indicated mathematical
classes. They do not decide whether an arbitrary candidate
is Simple.

    from point_widths import System
    I, L = (0,), ((0,),)
    s = System([(1, (0, (0, I)))])
    assert s.independent((1, 0))
    assert not s.forces(1, (0, (0, L)))
    assert s.common(2, ((((1, I), 0), I), (((1, I), 0), L)))

Run from the repository root with PYTHONPATH=experiments.
For the last query the first name of the remaining comparison
is the candidate. It tests a I b I = a I b L. In the
premise x,x I the 0 denotes x. The first result is the
split at an abstraction. The negative result keeps x
unexpanded and changes I to L as the argument of x.

The [tests](../tests/test_point_widths.py) include the
overlap example above. A separate example uses k,x and
k (λz.x (k x I)). At widths 2,0 for k,x, the final slot
can be freed with one extra binder but cannot be freed at
a bare name. Finite cross-checks use the named reducer
from issue 61. In particular the nine explicit probes use
N=2 and H=1 for small test cases. These small probes are
an empirical test of the calculation. The general proof
chooses larger bounds. The additional assignment checks
cover the 100 neutral trees through six nodes on two
names with six width profiles each. No time limit or
search failure is used to certify a negative answer.
The reference implementation may exceed the Python
recursion limit or available memory on large trees.
No result about unrestricted individual recovery follows
from computation alone.

## Further direction

The sharp counterexample can use a new candidate per
system and per target order bound. A universal numerical
dispatcher, or a single reader for all limits at once,
would be stronger. Try an extension of
[C070](../research/claims/C070.md) with an extra arbitrary
open parameter retained by the commands. An enumerable
disjunction of equations on the parameter should then be
a single β-equality. Apply it to all finite descriptions
at once. The larger question is whether arbitrary positive
identities can be treated without an explicit final switch.
