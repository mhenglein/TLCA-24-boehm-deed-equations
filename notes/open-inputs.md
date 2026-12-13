# Closed solutions with fixed free parameters

13 December 2026 · TLCA-24-open-inputs · [issue 61](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/61)
· base `5f3685caf0eafdeeb69acc7a7ad3b2d7fcbc46e7`.
Started at `af0eb4bbb5ee400b3814dbbcf19a7bf14964bc8d`, then moved
the unpublished branch forward after A013. No input to these proofs
changed.

## Route and tests

Use the [approved question](../research/problem.md). Compare all four bodies
over a common context. Keep the parameters fixed when assigning marker
readings. Work with the actual wrapper, since the closed-body substitution
used for normalized deeds would also replace parameters.

1. At zero, cancel a neutral head or separate it from a residual lambda.
   Check the gap of exactly one against I and K, and swap the sides.
2. On the positive diagonal try C015 with a fixed parameter. Test the
   C013 mechanism by forcing the controller to I with a free head and
   compiling both programs under that controller. Check eta freedom even
   under internal binders and keep the controller closed. Use C018 off
   the diagonal.
3. Test a single fresh occurrence by recovering all tail variables.
   Compare hidden lengths at a common finite upper bound, including
   zero. Check whether changing the quantifier on parameters changes the
   inference.
4. Check the critical obstruction and arity split in Lean and use direct
   small examples as controls. Keep bounded checks separate from proofs.

## Result

One fixed free name changes the answer even for eta-free inputs. For
example, at lengths (0,1) compare the two equations

    a X = (λx.a I) X           a X = (λx.a K) X

where I = λu.u and K = λuv.u. The first asks X = I, the second X = K.
Neither encoded equation has a solution. They ask a = a I and a = a K.
This is already a loss with all open probes available.

Here is the full classification for **any nonempty finite context**.
Each row applies to unrestricted beta-normal forms, eta-free bodies
and wholly eta-free inputs. Yes means **both** inclusion and equality
transfer in the direction from encoded to original solution sets.
No means that *identical* observations can hide different original sets.

| Ordered lengths, allowing either order | Closed probes | Also probes using the input context | Also one fresh name |
| --- | --- | --- | --- |
| (0,0) | Yes | Yes | Yes |
| (0,1) | No | No | No |
| (0,n), n ≥ 2 | Yes, always empty originals | Yes | Yes |
| (1,1) | Yes | Yes | Yes |
| (m,m), m ≥ 2 | No | No | Yes |
| Distinct positive lengths | No | No | No |

With **empty context**, pairs involving zero have no instances. For
positive lengths the closed-probe answer is yes exactly at (1,1) for
unrestricted inputs, and at every equal length for either eta restriction
([C018](../research/claims/C018.md)). With one fresh name it is yes exactly
at equal lengths in all three classes. The last column in either table
reading already holds with just the closed probes and probes of the form
U z for closed U and one fixed fresh z. It also holds with all open probes.

### What is observed

Read [Böhm's sheet](https://tlca.di.unito.it/opltlca/opltlcasu31.html)
in pure beta conversion. Work modulo alpha, with capture-free substitution
and full congruence, including under lambdas. No normalization assumption
on witnesses. Let Γ be the common finite set of allowed free names.
Its names need not all occur. Write Λ(Γ) for terms with free names in Γ
and Λ₀ for closed terms. A parameter stays a free variable during comparison.
The initial lengths m,n are exact, from the maximal prefixes of F,G.
A body is the remaining variable-headed beta normal form. Clean means
no syntactic eta redex inside that body. There is no eta conversion.

Use one sequence c₁,c₂,… in source order for all comparisons. Each needed
prefix consists of closed beta-normal markers with a closed decoder
returning the corresponding projections, as in
[C014](../research/claims/C014.md) and [C020](../research/claims/C020.md).
This includes both marker choices on the sheet. For length m set

    Dₘ(F) = λs.F (s c₁) … (s cₘ)          s fresh
    E_T(F,G) = { S in T | Dₘ(F) S = Dₙ(G) S }
    O(F,G)   = { X in Λ₀ | F X = G X }.

E without a subscript uses Λ₀. All equalities of terms are beta
convertibilities. At fixed (m,n), compare any two pairs (F,G),(U,V)
in the class with these same ordered lengths. Ask whether
E_T(F,G) ⊆ E_T(U,V) implies O(F,G) ⊆ O(U,V), and likewise with equality.
For the middle column take T = Λ(Γ). For the last column z is outside Γ.
In each negative case the encoded sets coincide, so orient the pairs
toward the missing original solution for an inclusion failure.

The information is the solution predicate for each S. It gives neither
the two code terms nor proof lengths. X and S are different roles. We
keep X closed even when an observation mentions a variable. A test may
depend on X. This is a logical determination result, with no algorithm
assumed for beta equality.

### The sheet and the wrapper

The wrapper works as syntax for every normal F, including m = 0 when
D₀(F) = λs.F. Contract the m displayed applications. Replacing each
prefix variable by a neutral s cᵢ creates no redex. The free names
of F survive, and exactly one lambda leads the result. Consequently
the result is a **deed exactly for closed F**. At zero the head is
necessarily free. Open wrappers need the convention of studying the
displayed equation even though one or both codes are outside the
sheet's class of deeds. The common fixed-point solution for deeds
does not extend to all such equations, as the first example shows.

If the *terms* and lengths are supplied, [C019](../research/claims/C019.md)
already recovers each input by a decoder, even at zero. With hidden
lengths, adding unused trailing prefix binders preserves the code.
These are precisely the collisions under shared markers. For instance
a and λxy.a both give λs.a. This qualification to the sheet's mapping
claim is separate from observing E. Nothing here changes the
[problem](../research/problem.md).

## Ordinary proof at fixed lengths

### Zero, one and unequal lengths

At (0,0), E_T asks F = G. Both F and G are neutral. Reduction of F X
or G X cannot contract the outside application. A common reduct
therefore forces F = G. The converse is congruence. Both predicates
are constant, with the same truth value.

At (0,1), the example above follows by the same cancellation on a X.
The terms a and a I are distinct normal forms, as are a and a K.
At (0,n) for n ≥ 2, the G X side has a lambda reduct. The other
side F X remains an application with a free head. Confluence forbids
equality even for divergent X. Reversing sides changes no answer.

At (1,1), read X by S = λz.X with fresh z. More generally the encoded
predicate at S is exactly the original predicate at S c₁. Reusing the
same witness can fail. Take F = λx.a x I, G = λx.a I I, c₁ = K.
The original accepts I while the encoded equation at I compares
a K I with a I I.

At unequal positive lengths use [C018](../research/claims/C018.md).
For each length i take Lᵢ = λx₁…xᵢ.x₁ and Mᵢ = λx₁…xᵢ.x₁ x₁.
Both (Lₘ,Lₙ) and (Mₘ,Mₙ) accept every probe, including every open one.
At X = λuv.u u the first pair has two different normal forms.
The second accepts because X X reduces to λv.X X. Repeat under fresh
binders for the difference in lengths. The examples are wholly eta-free.

### Why one fixed name defeats closing

First take two slots x,y and one fixed name a. By
[C006](../research/claims/C006.md) take closed H with H B = H (λw.B w)
for every closed B but not for a fresh variable. Put J = λb.H (λw.b w).
Thus H and J agree on every closed argument and differ on a fresh one.
They need not be normal. Translate any program t by leaving variables
unchanged, descending under fresh binders, and using

    [u v]ₓ = x [u]ₓ (x [v]ₓ)         C(t,y) = x [t]ₓ y.

This uses the guarded application of [C017](../research/claims/C017.md).
Inside [t]ₓ each translated application has a variable head and an
application as last argument. No translated abstraction can have an
eta redex at its root. The outer call C(t,y) ends in y, with no
lambda around the call. At x = I all guards disappear by beta
conversion. Form three bodies

    P = a x C(H,y)       Q = a I C(H,y)       R = a I C(J,y).

Prefix each with λxy, followed within that prefix by any desired extra
unused binders. The final field is an application, so the *whole inputs*
are eta-free. Compare P with Q and P with R under the same prefix.

On a row x := A, y := B, cancellation of the two applications headed
by a gives

    P = Q    iff    A = I
    P = R    iff    A = I and H B = J B.

Only after forcing A = I do we remove the guards. For a closed probe S,
A = S c₁ and B = S c₂ are closed. Both encoded sets are exactly
{S | S c₁ = I}. The constant-I probe belongs and the constant-K probe
does not. In the originals, after applying X cancel the common residual
lambdas. Now y is fresh. The first set is [I], the beta class of I,
and the second is empty. All other input parameters may remain unused.

**Failure of a relative C015.** In the finite list P,Q,R, assign x := I
and y := b fresh. Then P = Q and P ≠ R. No closed assignment to x,y
reproduces this pattern while fixing a. This rules out the desired
strengthening of [C015](../research/claims/C015.md), even if the first
slot is allowed to move. [C033](../research/claims/C033.md) through
[C035](../research/claims/C035.md) also close or transform the
program's inputs. They do not supply an embedding fixing a.

Even one variable to be closed suffices for this failure. In these
three bodies replace x,y simultaneously by t K and t K₂, where
K₂ = λuv.v and t is a new free variable. Before assigning t both
replacements are neutral and clean. Under a local
binder they contain no local name and cannot become a bare local
variable, so the replacements preserve beta normality and eta freedom.
The choice t := λp.p I b gives back the failing pattern. Every closed
t has two closed projections.

### Why the new name must be fresh

The following extension is useful when probes may use Γ. For any
finite Γ there exist H,J in Λ(Γ) such that

    H B = J B for all B in Λ(Γ),        H b ≠ J b for b outside Γ.

Use the [C007 enumeration](../research/claims/C007.md) with seed s,
successor N and output B. Let t = λp.p a₁ … aₖ list Γ, with t = I for
k = 0. Carry it in a pair ⟨s,t⟩ = λp.p s t. Use the closed operators

    N' = λp.⟨N (p K), p K₂⟩          B' = λp.B (p K) (p K₂).

After i steps the pair contains Nⁱ s and t, by induction using the
projections. Every term W in Λ(Γ) has a closed reader λu.W[aⱼ := u πⱼ]
with πⱼ the corresponding k-ary projection. Applying that reader to t
returns W. Thus B' enumerates Λ(Γ) up to beta, even when W diverges.

Use the C006 construction with this stream. In the notation of
[Plotkin](../formal/FrontierResearch/Plotkin.lean), take z and r to
be its auxiliary and state terms at the new seed. Use the two programs

    H = λy.fire (Ω y) z r          J = λy.fire (Ω (λw.y w)) z r.

Here Ω = (λu.u u)(λu.u u). The sample and propagation equalities require
the operators N',B' closed and permit **any seed**. Hence they give
agreement on all of Λ(Γ). For separation suppose H b = J b. Substitute
I for all old parameters and leave b free. Now z,r have closed instances,
so [Trace.separate](../formal/FrontierResearch/Trace.lean) rules out
this equality. This last step uses substitution only in the forward
direction. It never infers open equality from closed instances.

Use these H,J in P,Q,R with x,y fresh for Γ. Now all probes in Λ(Γ)
give second readings in Λ(Γ). The same calculation gives identical
encoded sets on that larger domain, with [I] and the empty set as before.
This also defeats a version of C015 requiring the new values merely to
lie in Λ(Γ) while fixing Γ. The one-variable packing argument still
applies. With no parameters to fix, C015 itself applies. With no
variables to assign, the pattern is unchanged.

### One occurrence suffices

At a common positive length d, fix closed X. After applying X there
remain d−1 actual lambdas on both sides. Open them with distinct fresh
variables y₂,…,y_d. Reabstracting gives the converse. The resulting
body equality is equivalent to F X = G X, without eta. Equivalently use
a table returning X at c₁ and yᵢ at cᵢ for i ≥ 2. The table is
λv.decoder v X y₂ … y_d. The calculation of
[C001](../research/claims/C001.md) leaves Γ alone.

To use only one fresh occurrence, replace the tail entries by u πᵢ,
with projections numbered in that tail. Abstract u over the table
and apply to a fresh z. This gives U z with U closed. A true equation
persists by substitution. In reverse replace z by λp.p y₂ … y_d.
Every projection then gives the corresponding yᵢ, and Γ is untouched.
This extends [C008](../research/claims/C008.md). At d = 1 use the closed
constant table. The probe depends only on X, d and the markers,
so inclusion transfers, and applying it twice gives equality.

The same reasoning works for open X after choosing the new names
fresh for X too. In that variant the table may also mention the free
names of X. It is not an assertion about closed probes.

## Hidden lengths

Let L be a set of ordered pairs (m,n) of allowed lengths. An equation
may use **any** pair in L, independently of the other equation.
Keep Γ, the markers and the observation domain common. Discard pairs
with no instances. Define

- D as the diagonal pairs marked yes for the chosen column and class.
- Z as (0,n) and (n,0) for n ≥ 2, when Γ is nonempty.

Then inclusion and equality each transfer exactly when **L is contained
in D or L is contained in Z**. This allows unbounded lengths. If both
comparisons are instead promised to have the same ordered pair, the
fixed-pair table alone applies, whether or not the pair is disclosed.

Here is a length-independent rule on the diagonal with fresh probes.
At (0,0), test any one S. To cover hidden lengths by a single formula,
use c₁ from the shared sequence, or any dummy marker if only zero is
allowed. For every closed X,

    X in O    iff    every observed S with S c₁ = X belongs to E_T.

At positive lengths, for necessity apply the same tail to F X and G X. For sufficiency
the exact test just constructed is one of these S. At zero use the
constant probe to avoid a vacuous universal and the (0,0) calculation.
The rule works on closed probes too for lengths 0 and 1. It proves
inclusion across these lengths. The formula needs the first marker.
The proof of transfer only needs the two equations to share it and
have suitable decoders at their actual lengths.

For **empty Γ, clean bodies and closed probes**, D includes every
positive diagonal. To compare two such lengths, pad the shorter pair
to the larger with unused trailing prefix binders. Codes do not change
by C019. In the originals, after applying X and opening the old common
tail, the two bodies merely acquire the same number of unused lambdas.
Cancel or add these lambdas to see that the answer is unchanged.
The stripped bodies remain clean. Apply C017 at the common length.
This argument does not require the first reading to stay X.

For L contained in Z the originals are all empty. A failing fixed pair
already disproves transfer for any L containing it. Finally, mixing
a diagonal (d,d) with Z fails. Use the same free body a under every
prefix, ignoring every binder. All four codes reduce to λs.a and accept
all probes. The diagonal original accepts every X and the gap original
accepts none. This also identifies the failing direction of inclusion.

## Changing the parameter quantifier

The table above holds names fixed. Here are separate ordinary results
to distinguish two other readings. Keep the original lengths even
after substitution. Substitute into the wrappers, with no renormalization
or remeasurement of inputs. A substitution may expose a redex or
additional leading lambdas. For σ mapping every parameter to an arbitrary
closed term let Eσ be the closed probe set after substitution. Compare

    indexed data    { (σ,S) | S in Eσ }
    intersection    { S | for every σ, S in Eσ }.

The **target is still O with the names fixed**. For nonempty Γ and the
same ordered pair in both equations, inclusion and equality have these
exact additional classifications.

| Data | Unrestricted normal inputs | Clean bodies or wholly eta-free |
| --- | --- | --- |
| Indexed | (0,0) and Z | every diagonal and Z |
| Intersection | (0,0) and Z | (0,0) and Z |

At (0,0) true fixed equality survives every substitution. Conversely
distinct normal forms have different closed instances by
[Sharp.oneTag](../formal/FrontierResearch/Fixed.lean#L46), the
tagged-instance lemma of [C009](../research/claims/C009.md). It
replaces each name by Ω applied to a distinct closed lambda tower.
Thus inclusion transfers.
Z is automatic. Unequal positive lengths still fail by the closed
examples. At (0,1) compare (a, λx.a I) with (a I, λx.a).
Their encoded equations are reversals after every σ. The originals
have [I] and the empty set. Swapping sides covers (1,0).

For **indexed clean data** at positive equal length, apply C015 to
the four bodies with *all* the slot names and parameters as variables.
Start them at X, the fresh tail and the unchanged parameters. The new
closed assignment consists of a tuple plus a possibly changed σ.
C014 realizes the tuple by a closed S. A failure of inclusion of the
originals therefore gives a failure at one common (σ,S). The same
method even works starting at an arbitrary assignment of the parameters
and an arbitrary X, with the tail fresh for both. It does not promise
to preserve that assignment.

For **indexed unrestricted data**, above length one use C005 directly.
At length one, use H from C006 and U = C(H,a), V = C(H,λw.a w).
Use λx prefixes on

    a x U            a I U            a I V.

The third body has an eta redex. At any closed instance A of a,
if A converts to a lambda, its expansion converts to A by beta and
the two right sides agree. Otherwise A has no lambda reduct. Cancel
the two applications to force x = I and invoke C006 at A. Thus the
two comparisons have the same indexed data. At fixed a, cancellation
and C006 at the variable give [I] versus empty. This is the C005
argument with its second slot made a parameter.

For the **intersection** even clean unary inputs can fail. Use the
closed H,J above and replace y by the parameter a in P,Q,R. Prefix
by λx, appending unused binders for any larger common length. If
S c₁ = I, both equations hold for every closing substitution since
H A = J A for all closed A. Conversely testing a := Ω forces S c₁ = I
by cancellation, since Ω has no lambda reduct. Both intersections
are identical. With a fixed, H a ≠ J a and the originals again give
[I] versus empty. This also shows directly why universally quantifying
the free name in a membership test changes that test.

### If the target itself quantifies over substitutions

Write O∀ for the closed X that solve the original equation **after
every closing substitution**. A solution with the names fixed always
lies in O∀ by substitution. The unary intersection example shows the
strict difference at X = I. A single chosen instance is different again.
With a := I, the pair (a, λxy.a) admits X = λy.I, although the original
with a fixed has no solution.

For completeness, at fixed lengths with nonempty Γ, both inclusion and
equality transfer to O∀ exactly in the following cases.

| Data | Unrestricted normal inputs | Clean bodies or wholly eta-free |
| --- | --- | --- |
| Indexed | (0,0), (1,1) and Z | every diagonal and Z |
| Intersection | (0,0), (1,1) and Z | (0,0), (1,1) and Z |

At zero on both sides, substitute the C009 rigid tags. Applied neutral
heads stay rigid, so equality at X forces equality of the tagged forms,
hence equality before tagging. For Z even mapping every name to Ω
gives an impossible comparison of a rigid application with a lambda.
For (0,1) the reversal example above still separates the originals
by taking a := Ω. At (1,1) use the constant-X probe under every σ.
The unequal positive and unrestricted higher diagonal counterexamples
are closed. For indexed clean data the argument with C015 already
allows an arbitrary starting assignment.

For intersection data at equal length at least two use P,Q,R with
the **closed** H,J and the actual second slot y. Their intersections
again agree exactly at S c₁ = I. Sufficiency uses H B = J B for the
closed second reading B, and necessity uses a := Ω. But at X = I
the first comparison holds under every closing substitution, whereas
the other fails for a := Ω since the residual y is fresh.

## A stronger loss with all slots used

This ordinary extension is separate from the Lean classification. Let
f,g be arbitrary closed programs. At length d ≥ 2 retain the fixed head
a, slots x,y and any remaining slots w₃,…,w_d. Put

    W = y w₃ … w_d                  pack Z = λp.p I Z
    D = x K                         Z = x K₂
    L(t,u) = D [t]ᴰ u.

The brackets use the previous translation with both guards now D.
Take H,J as in the proof for Λ(Γ). Compare the first body with the
second and with the third under the same full prefix.

    a W x        L(f,Z) L(H,y)
    a W (pack Z) L(g,Z) L(H,y)
    a W (pack Z) L(g,Z) L(J,y)

Every prefix name occurs. D is neutral and clean. Packing ends in an
application Z. The compiled programs and the whole inputs are eta-free.
At first reading A, cancellation forces A = pack (A K₂), hence A K = I.
Thus both guards disappear. For any second reading in Λ(Γ) the last
field agrees. Both encoded predicates are exactly

    A = pack (A K₂)   and   f (A K₂) = g (A K₂).

After the first original application, y is fresh, so the third body
cannot agree with the first. The second agrees exactly on the closed
beta classes of pack B with closed B satisfying f B = g B. Indeed one
direction takes B = A K₂ and the other uses (pack B) K₂ = B. The same
projection proves injectivity on beta classes. This gives the packed
loss of [C011](../research/claims/C011.md) with zero eta redexes and
one fixed free head for closed probes. The common observed set can
depend on f,g. No decidability or uniform hiding of every equation
behind one fixed observed set is claimed.

## Computing the observed sets is a different question

Here is a short ordinary consequence of the fixed head. Even with just
one allowed name a and wholly eta-free inputs, equality, inclusion and
nonemptiness of E are undecidable at **every** ordered pair except (0,0).
At (0,0) compare normal forms syntactically modulo alpha.

Take an arbitrary term T. Deciding T = I is impossible by the
[Scott-Curry theorem, §6](https://cspages.ucalgary.ca/~robin/class/521/lectures_lambda/intro-lambda.pdf#page=30).
Replace the free names bᵢ of T simultaneously by a πᵢ using projections
for their list. Call the result T′. Then T = I iff T′ = I, by
substitution forward and by replacing a with λp.p b₁ … bₖ in reverse.
The empty list requires no replacement.

Swap sides if needed so n ≥ 1. Put the following bodies under prefixes
of lengths m and n, with x the first slot of the right side.

    a I I                  a x (x [T′]ₓ)

Every operation here is effective on syntax. Even if T has redexes,
both inputs are wholly eta-free beta normal forms. The extra slots
are unused. Cancel the rigid a. The encoded equation forces S c₁ = I,
then the final field asks I = T′. Thus E is either empty or exactly the
set of probes reading I first, which contains λz.I. Using T = I as the
reference equation, inclusion from the reference, equality with it,
nonemptiness and even membership at λz.I each decide the same test.
This explains why [C023](../research/claims/C023.md) cannot extend to
clean inputs with fixed parameters. It does not change the logical
implications in the main table.

## Evidence and limits

The five new modules use the existing finite syntax, parallel beta
conversion and raw `code`. The finite context has indices below k,
with the prefix occupying the low indices inside the body. In a
length n+2 body, x,y have indices n+1,n, and the first parameter has
index n+2. This matters because the closed-body helper `normalized`
would treat parameters as additional slots.

- [classification](../formal/FrontierResearch/OpenInputs/Classification.lean#L201)
  proves the two fixed-pair biconditionals. The extra flag adds probes
  U z. The hypothesis on the class is inclusion between `Clean 1`
  (whole-input eta freedom with one allowed name) and `Input (m+k)`
  (arbitrary neutral normal bodies with k allowed names). Each stated
  class for k ≥ 1 fits by weakening scope and stripping eta-free prefixes.
  Only the left marker hypothesis is needed by this theorem. The
  application here always takes admissible markers at both lengths.
- [relativePrograms](../formal/FrontierResearch/OpenInputs/Relative.lean#L53)
  and [guardedLoss](../formal/FrontierResearch/OpenInputs/Guard.lean#L76)
  give the stronger failure on old names. The scope condition is on
  the second reading alone. Taking k = 0 uses one parameter and closed
  readings. Taking k > 0 handles the middle column. The positive cases
  there already use only closed probes.
- [oneFresh](../formal/FrontierResearch/OpenInputs/Fresh.lean#L41)
  puts the closed factor before the input context and both bodies.
  [hiddenDiagonal](../formal/FrontierResearch/OpenInputs/Hidden.lean#L10)
  and [hiddenClash](../formal/FrontierResearch/OpenInputs/Hidden.lean#L56)
  check the uniform diagonal rule and the diagonal versus gap loss.
- The hidden-family combination, the one-variable packing observation,
  the closing-substitution tables, the stronger all-slots construction
  and the undecidability reduction are ordinary proofs here.
  The empty-context row uses the existing C018.
  The [handoff](../results/open-inputs/README.md), [review](../reviews/variants.md)
  and [joint verification](../results/README.md#two-variants) distinguish
  the checked statements from examples and integration checks.

These results answer the specified recovery questions about predicates
on solutions. They leave the sheet's choice of observation unspecified.
There is no claim of an official solution. One next question is whether
inclusion at (1,1) with one parameter is already as hard as inclusion of
arbitrary computably enumerable sets under computable many-one reductions.
