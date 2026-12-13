# Review of the sharp boundary and the decoding results

13 December 2026 · A009 · [issue 29](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/29).
The [draft](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/7d1a2294dc96d3a6f9cba53bedd99a8a16160ab2)
pins the proof at 6dff66a. These are internal Codex readings.

## Integration checks

- In the positive result, stripping means removal of every leading lambda.
  The control λab.a b now belongs to the domain. The negative example uses
  P twice, with zero eta redexes each time. Q has zero and R has one.
  The count includes all closed subprograms under the binders. The
  independent EtaFree predicate coincides with count zero.
- The first arity attempt (8b269c9) used unshifted inner indices for
  two lengths. This aligns the last argument. The integrated theorem
  reverses the fixed sequence separately for each length, so slot m in
  an (m+1)-ary body always reads source position zero. The two reflexive
  comparisons need only agree within each pair.
- The individual decoding attempt (a8bcea8) used scope to forget the
  environment beyond the prefix. To cover open forms, readout now weakens
  the code under fresh binders. The refill identity restores all indices,
  including those beyond the prefix. The padding iff is about beta equality
  of codes. Its conclusion is syntactic equality of the shifted bodies.
- The marker generalization replaced the audited projection Markers.eta
  with Markers.separation. C014 proves the eta-free branch and the new
  numeral decoder supplies the other. The old controls and proof files
  were rebuilt. The restriction to closed beta-normal distinct markers
  remains in both branches.
- The first combined build exposed a caller still passing evidence for
  the entire prefix. The first paper test caught moved theorem lines.
  Both repairs are included in the clean verification. See the [modular
  receipt](../results/sharp-boundary.json) and [portable checks](../results/sharp-portable.json).

The finite pattern result still chooses its probe after the family is given.
The inclusion theorem supplies no algorithm for checking beta equality.

## Independent ordinary reading

The mathematical reader started with the sheet and Coda and examined the
paper without opening Lean. The reader reconstructed the cyclic decoder,
the beta inverse, the two reflexive comparisons at unequal lengths and the
separating X. The single-redex argument was accepted conditional on the
established H witness. This reading did not independently reprove that witness.

The reader raised three points.

1. A suspected stale proof link was checked against the committed source
   and the PDF annotations. Both pin 6dff66a, including the Inverse links
   on page 14. The older pin 0a88941 belonged to the preceding draft.
2. Appendix I now explicitly starts the numerals at one and says that
   D(F) ignores the argument at arity zero. The readout applies the code.
3. Page 1 emphasizes the closed-input assumption. Open wrappers and the
   unequal-length cases are treated separately. Closed probes and original
   candidates have different roles. In fact the strengthened inclusion
   theorem allows even open original candidates. The broader question
   about what one may learn has no prescribed unique answer.

## Independent definition and proof reading

A separate reader compared the sheet and Coda with the integrated proof
6dff66a. The verdict was PASS for the stated formal scope. The reader
checked the syntax count against EtaFree, all compiler guards, universal
quantifiers and exact packed image, transfer to normalized equations,
the Church rotation, open readout, padding and zero-arity cases, source
order of both comparisons and the tuple relation. No vacuity or arity
order error remained. Two qualifications merit explicit treatment.

- The reader cautioned that the interface mentions a supplied decoder.
  On readback that is one branch of a disjunction. For distinct closed
  beta-eta normal forms, closed, nf, the left alternative of separation
  and distinct are precisely the four required fields. Observe.decoder
  constructs the decoder in Lean in this case. No external separation
  premise is needed. Church.admissible supplies the right alternative
  for the first positive numerals. This does not assert separation for
  all distinct beta-normal terms.
- The reader suggested assuming validity at both lengths for a literal
  deed statement. The public statement does so. The Lean implication
  needs validity only at the left length since the positive case forces
  equal lengths, and the negative comparison is reflexive even for arbitrary
  markers. The [guide](../formal/README.md) spells this out. When both
  lists are admissible, normalize proves all four outputs are deeds.

The raw beta inverse permits open inputs. The normalized side corollary
requires Input (closed after wrapping) and allows arbitrary candidates.
These results do not make arbitrary open inputs into deeds.
