# Preserving positive equations under binders

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · planning base `ca9900f464a100de3d94849b8a268261b591b561`

## Target

Move past the ground restriction of [C082](../research/claims/C082.md).
Find a closed assignment at all common arities that realizes an open
law, with its local names still free, and reflects every normal
comparison to X and the free tails. Test a pair of patterns that may
have different shapes, including applications of the very reader being
constructed. This would remove another source of possible hardness.
It would answer [Q008](../research/questions/Q008.md) only if such
implementations suffice for arbitrary positive equations.

## Route to check

Fix closed X =β ηX. Use a variable a for the candidate. Let

    Pₐ(x) = [x,G(a,x)]          Qₐ(x) = [x,H(a,x)]
    [u,v] = λk.k u v

with G,H normal, x only as data. Suppose X P_X(x) =β X Q_X(x)
at a free x, with subscript X indicating substitution for a.
A naive merger for an input t decodes x as t applied to a
projection, then identifies Pₐ(x) and Qₐ(x). At an unexpected
t the projection can activate an arbitrary nonnormalizing term.
Even on a valid pair, comparing a field against G or H may increase
the size of the terms to compare. Thus a general induction on form
size is missing.

Instead put

    W(t)   = λj.j t
    Rₐ(t)  = λj.t (λx y.j Pₐ(x))
    Sₐ(t)  = λj.t (λx y.j Qₐ(x)).

If R_X(t) =β W(t), the occurrence of the fresh j in a common
reduct forces t =β P_X(u) for some u. All occurrences in the
left side start with a protected j P_X(u), with the payload
understood up to β. Verify this by a substitution-stable marking
argument even for open untyped t. Then S_X(t) =β W(Q_X(u)).
Interchange P and Q for the reverse orientation. Hence for all
terms t,u, including open ones,

    R_X(t) =β R_X(u),   S_X(t) =β S_X(u),
    W(t) =β W(u)  or  Across(R_X(t), S_X(t), W(t), W(u))
        imply   X t =β X u.

Generalize this property to any three suitable expressions R,S,W
with consistent substitution. Use the [merger](../research/claims/C074.md)
in the recursive equation

    A t =β M(Rₐ(t),Sₐ(t),Wₐ(t))       at a = A.

The two pair inputs at A give identical R,S and supply opposite
endpoints as W. Hence this law holds at A with the parameter free.
To prove reflection, avoid assuming that every argument supplied
to A was a pair.

## Typed reductions and their histories

Use two classes of terms with small contained in general. The
variable context specifies which variables are small. A small
operator applied to general data gives a small term. A general
operator applied to small data gives a general term. Abstracting
a general variable from a small body gives a small term, and
abstracting a small variable from a general body gives a general
term. All normal inputs are general when their prefix names are
small. R,S,W must give general terms from small a and general t.
In the patterns above j is small, so the two-argument continuation
can accept general x,y and is itself small. The use of x as data
is sufficient.

Add small atoms for the tail tags Ω Tᵢ, and a small protected
call for A via a gate as in C082. Neither Δ nor a gate can be
small, since the duplicated variable could not be general.
Thus bare Ω and a bare gate applied to itself have no ordinary
reading. The call opens to the protected F of C074. The remaining
G command and cells are internal to a history.

A reading assigns terms modulo β to the ordinary constructors.
It maps a tail tag to the corresponding free name shifted by the
number of surrounding binders. It assigns X t to a call when
the argument has reading t. A history with the same reading
has a retained first field of value R_X(t), a final G parameter
of value S_X(t) and an ordered list of values

    R_X(t) repeated m times, W_X(t), S_X(t) repeated n times,

where m,n ≥ 0. The list starts at the live argument of F and
continues in its cells. Each complete F transition prepends
one R. A G transition appends one S. Equality of histories
matches both retained endpoints. The middle entries therefore
agree or lie across those endpoints. The displayed semantic
property gives uniqueness. No bound on the number of repeated
fields is required.

Check substitution of typed terms for bound variables with a
corresponding substitution of their readings, weakening through
binders, restoration after every parallel step by free steps and
preservation by free steps. Use the existing budget theorem to
project a join to a common readable term. This must handle nested
calls inside the history and newly substituted applications.
Recover the promised β comparison at the actual encoded solution
using the shared decoder. Test all cases against the typed and
syntactic hypotheses before drawing a conclusion for recovery.

## Related searches and scope

The [partition theorem for closed terms](https://doi.org/10.1017/S0956796899003548)
does not directly give the law at a free parameter. The
[problem listing](https://opentcs.cc/problems/the-equational-meaning-of-deeds/)
reports the historical question. Searches on term-model embeddings,
unification and admissible rules did not give a ready representation
theorem for the present hypotheses. This is a limited search,
without a priority claim. The other open investigations concern
composing multiple laws and arbitrary substitutions into a normal
equation. A positive result here does not decide whether every
Simple X is recoverable.

## Simpler implementation after independent review

Keep the tape argument above as the first approach. The reviewed
alternative puts a separate wrapper J = Ω T₁ outside the payload h
and gives all merger commands their literal interpretation on the
readings of the fields. Reserve Ω T₀ for cells. The tail tags start
at 2. The payload may now use nested mergers. The model needs only

    h(X,t) =β h(X,u)   implies   X t =β X u     for all t,u.

Read J z as X t whenever the reading of z is β-equal to h(X,t).
Then the displayed implication gives uniqueness. Use the three
protected arities of the main gate and the F,G gates to ensure
syntactic disjointness. Read the main call with input t as X t′,
with t′ the reading. The wrapper receives the result of unfolding
the main call. A typed h gives the required reading after the
unfolding.

For malformed inputs no occurrence analysis is needed. At
R_X(t) =β W(t), apply both sides separately to I and to
λv.P_X(π₁ v). These two arguments give equal continuations on
the R side, so the other side gives t =β P_X(π₁ t). The unsafe
projection is used only in this proof. Test a finite family
using the same extraction of the first coordinate.

## Outcome and a strict limit

The alternative implementation gives [C088](../research/claims/C088.md),
[C089](../research/claims/C089.md) and [C090](../research/claims/C090.md).
C090 covers the actual encoded inclusion at every
closed candidate. [C091](../research/claims/C091.md) shows the
constructed reader already tests all common normal consequences
over the abstraction-valued solutions. The methods handle arbitrary finite lists with
a shared projection, including ill-formed inputs in the proof
of reflection.

They suggest a Π⁰₂ sufficient condition for closed X. Require
X =β ηX. For every normal equation true at X with free tails
require a finite list of the concrete field laws true at X for
which the constructed assignment satisfies that equation. A
positive join script for the original equation is universally
quantified. The list, one open join per law and a join on the
constructed assignment are existential witnesses. All are finite
syntactic checks, since the fields are literal normal syntax
and the reader for a list can be constructed before verifying
any law. Reflection at the chosen deed then suffices for recovery.

The condition is too strong, even allowing all payloads under
this fixed wrapper. Take D = λz.z z I, R = D D and X = λp.R.
Every reduct of R is R followed by finitely many copies of I,
by inspection of the only redex, as in [C058](../research/claims/C058.md). Hence R is rigid and R =β R I.
By [C052](../research/claims/C052.md) X is recoverable. Its true
equation a I = a I I cannot be realized by a C088 reader. This
would require J h =β J h I. Cancelling the rigid operators
would imply J =β J h and then Ω =β Ω T₁, which is impossible
since both are fixed by reduction and syntactically different.
The equation is normal and neutral on both sides. It admits the
prescribed prefix with unused tails. The example concerns this
choice of reader, not the possible existence of a more general
Π⁰₂ characterization.

A next question is whether one can realize a positive law by
a reader permitting changes in the number of trailing applications
and retaining the safety of interactions with general variables.
A different issue arises for laws such as transposition of two
coordinates where no fixed coordinate extracts the same parameter
on both endpoints.
