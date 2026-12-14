# Can the first slot stay at the candidate?

14 December 2026 · [A030](../research/approaches/A030.md) · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `d4696c82fe4ad3e8ac177252df7fdf12ac9858b4`

## Question and proof route

One way to replace the global implication of C067 would be to test
the residuals only at closed assignments that keep slot one at X.
This is sufficient by substitution. Test necessity on the full class,
including internal η-redexes. C013 on its own does not supply a
recoverable unrestricted candidate.

Try X = λu.J (H u) where J has a rigid head. Arrange that H identifies
all closed terms but is injective apart from those identifications.
Then a b and a I agree at every closed tail but disagree at fresh b.
A possible proof that X still works must change the first entry.

1. Prove an exact realization lemma for the protected commands of C026.
   Treat the data field as an arbitrary term. For each integer test on
   β-classes agreeing on every sampled pair, use its value directly
   in the weight of F. An initial H conserves that test. Its converse
   for one distinguished class follows by sampling the class against I.
2. Use the gate and literal extraction of C032 twice. Enumerate all
   closed terms for X. For Y, enumerate the terms obtained from **normal**
   syntax by assigning every free name Y itself. This includes λ bodies
   with internal η-redexes and uses no test for membership in a β-class.
3. Give the tail variables disjoint rigid tags at Y. Parse a normal
   body after substitution, replacing a first application of the candidate
   by a J node, and a bare candidate by the corresponding abstraction.
   A tagged expression should be in the distinguished class precisely
   if it contains neither a tail tag nor a free local. Test by induction
   against an arbitrary tagless normal instance, decreasing the tagged
   side even when the other side grows. Compare both kernels on this
   syntax, including beneath binders. Prove a single row at Y exact at X.
4. Check at arity two and all larger equal arities. Transfer to actual
   deed equations, including the β-class of X in the restricted first
   slot. Review the distinction between a closure test at X and existence
   of some other exact row. The approach alone would not classify Point.

## Outcome and corrections

The proposed necessity is false. [C070](../research/claims/C070.md)
realizes the quotient, and [C071](../research/claims/C071.md) gives
the two readers and a single exact deed at Y. The motivating example
above is replaced in the theorem by a (L b) versus a (L I), where L
applies b to **all** further tail names. Even the wrapped inputs are
η-free. At two slots L is b. Tag absence is a property of the parsed
forms and does not require inspecting raw command subterms.
[Review](../reviews/point-slot.md) covers the induction and the
encoded comparison.

For clarity, substitution gives one implication only. Original
agreement forces agreement after closing the tail. The proposed
converse would make the first-slot family sufficient. The example
fails that converse even though one different row is exact.

A focused preprint and literature search on Plotkin terms, β-equality,
Visser partitions, the ω-rule and Böhm's deed equations returned the
[known partition result](https://doi.org/10.1017/S0956796899003548)
and [work on adjoining the ω-rule](https://arxiv.org/abs/0903.1374).
The first already treats partitions of closed terms. The second
changes the equality theory. No exact individual classification
emerged in this limited search. The [source notes](../sources/README.md)
record the older searches. This is insufficient for any claim of
priority.

**Next question.** Can any finite system of positive equations true
at a recoverable X be realized on a closed row preserving one chosen
disequality, when the row may change its first entry? This asks about
one finite pattern at a time. Even if the answer is affirmative, the
disequality is a negative β test whose complexity must be accounted for.
