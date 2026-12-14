# 14 December 2026 · Several active guards in equational induction

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [A030](../research/approaches/A030.md) · base `2cfe64e8d766e9314340b6bc7261dde519009bab`

## Mixed specialization

Use normal T(X,x) with all x immediately to the
right of a parameter pᵢ in the application pᵢ x.
Allow arbitrary other uses of pᵢ. Write separate
variables zᵢ for the x positions for each i. As in
[C140](../research/claims/C140.md) require rigid
unsolvable cores at free parameters. Assume Simple,
closed truth, and an equational application proof.
For any list d of actual argument values the desired
mixed identity holds with all zᵢ arbitrary when dᵢ
exposes a lambda, other zᵢ fixed at C=λ^N.I.
Choose N larger than the sizes of T before inserting
C and X. Replace each active pᵢ by

    λu.qᵢ u (vᵢ (u r^N)).

At the designated calls only there is a selected
vᵢ I. Other first arguments have fewer lambdas
or their exposed head after testing is q, r or
an unchanged variable. Check all introduced copies,
particularly under inactive binders, and split
successively with fresh heads. Give the selected
and ordinary heads different Boolean returns, then
qᵢ=λu t.dᵢ(t u zᵢ). The literal replacement for pᵢ
becomes ηdᵢ. This Boolean reading was suggested
by independent review. The initial alternative
used packet cancellation at qᵢ C (s I).

## Why the C140 proof does not apply directly

For the packet H=h W choose W=I^N,Δ,Δ with
Δ=λv.v v. Then C W reduces to Ω and is rigid.
No argument of W contains C. Use σ(b)=H and
τ(h)=C. First transport uses ordinary β with
marks H→b. After the interior induction, split
the distinguished z in U(q,z) into z at active
slots and ζ at passive slots. Transport this
separation through a reduction by lifting the
variable identification. Passive ζ always stays
a right child of a rigid operator. Substitute C
for just ζ. Transport marks across mixed equality
at the current tuple q. Lift through the rigid
guards to ζ, observing that C is normal, contains
no free names and cannot overlap a packet. Now
identify active z with h and use the distinguished
variable of the new generator at passive slots.
The generators thus satisfy

    σ L(r,z)=βU(d,h_A,z_P)
    σ R(r,z)=βV(d,h_A,z_P)
    L(r,C)=βR(r,C).

Here A,P form a fixed partition recording which
slots were active, passive. The tuple d may now
receive arbitrary parameters. This is the source
of the problem. In a later application at q, a
passive guard may activate, so inserting C may
create a new reduction across its boundary. The
old transport argument cannot lift through C.

## Selective release route from independent review

Use the following for **the second transport only**.
For E a finite set of constants containing h, allow
β and individual rules a→C for a in E. Write Ψ_K
for the substitution sending K⊆E containing h to C
and b to C W. A mixed diamond gives

    M →*_E P  and  M →*_β Q
        imply  P →*_β J and Q →*_E J for some J.

Use parallel β against parallel β with releases,
keeping constants outside binders. In particular
markings of released reducts transport through
β-conversion without releasing any packet already
marked on the given arm.

Adapt the contextual relation with constructors
and right expansion by these new reductions.
The special rule is

    ℛ_{E∪{z}}(t(z),L(q,z))   implies   ℛ_E(t(h),R(q,h))

requiring t(h) rigid unsolvable, z fresh. No
parameter tuple premise is needed. Left release
preservation uses a release of z for a distinguished
h and right expansion for ordinary variables.
Selective release preserves unsolvability of a
core by first renaming an occurrence with a fresh
variable, then using the head lemma. Prove related
substitution, left preservation and fresh weakening.
For h∈K⊆E prove the directional conclusion

    Ψ_K u reaches Ψ_K t by β-conversion and forward
    releases in E minus K whenever ℛ_E(t,u).

Use the premise at K∪{z} and L(q,C)=βR(q,C).
At K=E this gives β-equality.

Transport one h W→c marking, allowing any finite
set of the same marks on a released reduct of the
right, requiring equality after Ψ_E. In the rule,
an old h W comes from the interior premise. Use
induction, then supply C for z and cross L(q,C)=R(q,C).
Right releases can supply all distinguished C's.
For a new z W use the directional conclusion on the
interior with K=E, leaving z free. Transport backwards
to U(d′,C_A,z_P) via ordinary β and allowing forward
z releases in the path from U. Reclassify P at d′.
Separate the still rigid slots with ζ through the
identification. Since d′ lacks z,ζ the operators
cannot release. Thus no marked ζ W. Give these C,
use mixed identity with every other input at C or
z as required, transport to V and then to Ψ_E R(q,z).
Freeze all E constants on the actual right by
releases. Lift the b substitution there because C W
is closed rigid with no normal reduct and cannot
overlap z W. Identify z with h. Justify each inserted
release on actual syntax.

A term is disposable if every single h W on every
released reduct has c inessential after freezing.
Other packets freeze to the rigid C W so by C126
one may mark all finitely many together, using
confluence. Disposability is invariant through the
auxiliary generators by second transport. At the
partially marked endpoint of the first transport
all surviving h still occur in intact packets.
After marking all of them only b freezes to C W,
so C126 transfers erasure back before freezing.
Finish by applying τ with b kept free.

## Alternative route to check if needed

Another independent construction proposes using
C=λv.R v (v I), R=X I^d closed rigid, W=I.
The split for passive guards uses the selected call
v I in a field with rigid R. In second transport
mark h T for arbitrary T, asking for a preorder
in place of equality after freezing. Inside a
new rigid region R T (T I) promote a mark to the
whole raw h T. In the preorder allow substitution
of arbitrary rigid unsolvable terms for some marked
copies, so essentiality in the promoted result
is sufficient. The retained T should protect
essential support. This variant requires its own
lifting and compatibility proofs. It is not needed
if selective releases work.

## Simpler route by erasure

A third independent reading found an erasure argument
for passive pᵢ in rigid cores, without a second marking.
Try the following generalization. Use h as a fixed
free constant in the derivation. Call a term clean
for this note if every h occurrence is the **left**
child of an application, or the term is just h.
This condition is hereditary on subterms and preserved
by β-reduction. In particular T(h I) has clean sides.

Consider any axiom U=V using fixed free constants.
Suppose that for every list d of arbitrary additional
arguments, U d having a clean reduct implies U d=βV d,
and symmetrically. Does every equational step with
a clean source preserve β-equality? Try a relation
ℛ with variable, application, lambda, right conversion
and the single rule

    ℛ(t,U d)    implies    ℛ(t,V d).

This includes the axiom in every context. Prove
stability under simultaneous related substitution
fixing all constants. For left reduction induct on
the number of rules. At a root redex if the operator
derivation is a use of the special rule, combine
its premise with the unchanged operand derivation.
This gives a smaller proof on the same left redex.
After induction apply the rule at one **extra**
argument. A final right conversion on the operator
is similar. No rigidity is assumed. A clean left
side now gives β-equality by induction, since the
premise gives a clean reduct on the right by
confluence. Check exactly this contextual argument
in Lean if feasible.

To prove the criterion for an axiom T(h) use the
mixed identity. With all parameters applied (keeping
any missing ones as fresh variables under lambdas)
give the active slots their actual dᵢ h and replace
the passive ones dⱼ h by independent fresh variables
vⱼ. Keep extra arguments. If one side of T(h)
applied to this list has a clean reduct, that side
with the vⱼ must erase all of them. Indeed all the
dⱼ h are rigid with a naked h as a right argument.
Any surviving copy would violate cleanliness in the
lift of the reduction. Now expand every rigid dⱼ
to ηdⱼ at its other uses. With every guard active,
the Boolean splitting construction must allow
**independent arbitrary payloads**, not just dᵢ zᵢ.
Thus the two terms with vⱼ agree after expansion.
[C102](../research/claims/C102.md) transfers erasure
through η to the other term. Now both are independent
of vⱼ. By the mixed identity they agree at dⱼ C,
hence at dⱼ h. This would remove the entire rigidity
restriction on the two sides. It also suggests trying
several distinct payloads with the same guard.

## Chosen argument and scope

[C148](../research/claims/C148.md) checks the
contextual criterion by use of extra arguments.
[C149](../research/claims/C149.md) checks its
application using erasure, including any number
of leftover binders. The mixed identity in
[C150](../research/claims/C150.md) is an ordinary
proof. Correct the first Boolean projection above
to **qᵢ=λu t.t (dᵢ u) zᵢ**. The original one
only yielded dᵢ zᵢ. No hypothesis on the shape
of the two cores survives. Neither of the proposed
second transports is needed.

For background the [Jacopini technique](https://research.utwente.nl/en/publications/on-the-jacopini-technique/)
and its [applications to consistency](https://lmcs.episciences.org/726/pdf#page=9)
also analyze the effect of extending λ-theories
by equations. Here the question is preservation
of β from any specified hereditary region, with
a finite list of extra applications per use of
a given equation and a fixed free constant.
No priority claim.

## Next test on several different arguments to one guard

Try pᵢ R(x), allowing any normal R with x its
only free name and actually present. Under one
guard require the distinct R to remain distinct
at sufficiently high expansion of x. At a long
closed tuple C, R(C) retains that distinction.
Choose C with N inputs, returning the Church tuple
of its inputs. Use a long series of identical
arguments to inspect more than the length of
every source binder list, much less than N.

A detector at a guard should traverse every argument
of every local head in R, catching an outermost
x via the long prefix of C. Let r,c,v be fresh.
Use P₀=r and

    Pⱼ₊₁ = λd₁…d_m.c (v (d₁ r^m)) … (v (d_m r^m))
                      (d₁ Pⱼ^m) … (d_m Pⱼ^m)
    Kᵢ = λu.qᵢ u (v (u r^m)) (u P_H^m).

Split v once. Make sure the selected calls occur
only within the new packets Kᵢ R(C), every such
packet has a private selected occurrence and these
packets are normal, inert and disjoint, even inside
other tests. Give arbitrary independent readings
to those packets. At the remaining occurrences use
the projection qᵢ=λu t w.dᵢ u. One must handle
literal Kᵢ applied to inserted probes. For the
erasure argument replace the region by literal
h W packets using a single closed normal W larger
than the R. The earlier C148 then still applies.
This does not provide independent values to x and
ηx. Examine that case separately.
