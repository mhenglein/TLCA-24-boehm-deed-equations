# Two probes at the identity

13 December 2026 · [Issue 60](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/60) · [Publication](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/67) ·
[Paper, pp. 31–34](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/52e527a7b0f576831e1a189d06a06f9a36d39adb/output/pdf/tlca24.pdf#page=31) · [Receipt](../results/finite-member.json)

Two separate read-only AI reviewers worked on the mathematics and the
formal statements. The integrator ran the builds and replays. These
internal checks do not constitute human peer review.

## Ordinary proof

The first reader used the manuscript alone. The reader identified the
first and last slots, assigned I and fresh variables, and reconstructed
the two tests from equality under this substitution plus agreement on
one bare variable. Both marks can disagree only on the pair of distinct
original values I and y. The reader checked 11, 01, 10 and 00 with
original results 1, 1, 1 and 0. The last three rows already disprove
recovery by any readout from either member on whole η-free inputs.

The reader accepted this deduction conditional on the marked-row lemma
and requested a major expansion of its proof. The
[revision](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/a4e9a5dcf5e4e729c76489217507f83a1b9048bd/paper/tlca24.tex#L2094)
addresses each point.

| Concern | Change in Appendix S.2 |
| --- | --- |
| Could a tag reduce away? | Induct on all reducts of the packet, then cancel at a common reduct and reopen the fixed scope. |
| Does a bare name depend on spelling? | Specify binder positions and the de Bruijn indices of the two slots. |
| Could the program require an equality oracle? | Describe both code generators, including environment shifts and how a redex is copied as syntax. |
| Does an atom still use the old label? | Replace the old rule and name the open β-class represented by a packet. |
| What if a call opens or an η-redex appears? | Prove restoration under binders and at each call. The lambda rule uses the restored value. Opening a state at a fresh local keeps its mark. |
| Why does every application get the right result? | Give the induction for subterms under arbitrary binders, then use the sampled equality only at the root. |

The same reader reread the expanded section without consulting Lean.
The reader accepted all six points, including the sample balance and
the treatment of nested abstractions, on the basis of the existing
construction in Appendices K–O. No substantive objection remained.
The [final editorial changes](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/52e527a7b0f576831e1a189d06a06f9a36d39adb)
repeat the η-free restriction in the abstract and the common arity
in Theorem 8. The reverse implication now explicitly uses congruence
of the packets and state. The integrator rechecked these changes.

## Formal proof

The second reader inspected the [formal revision](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/2e994c8e27c0b61f9a5f376222bdd8df05e78546)
separately and found no gap in the scope, quantifiers or dependencies.

- [Sufficient](../formal/FrontierResearch/ProbeLimits.lean#L455) compares
  two equations with the same bit vector. It permits every readout.
  [HasMember](../formal/FrontierResearch/FiniteMember/Answer.lean#L52)
  asks for a member of the given list.
- [The two filters](../formal/FrontierResearch/Finite.lean#L56) distinguish
  testing the body from testing the full abstraction. A positive proof on
  the larger domain restricts to the smaller one. A collision on the
  smaller domain prevents recovery on either.
- [The marked row](../formal/FrontierResearch/FiniteMember/Realization.lean#L55)
  is chosen before the bodies. The program generates syntax. β-classes
  and their representatives belong to the proof. The conservation
  argument applies to unrestricted conversion.
- [twoProbes](../formal/FrontierResearch/FiniteMember/Answer.lean#L32)
  chooses one and the same pair for both domains. [binary](../formal/FrontierResearch/FiniteMember/Answer.lean#L45)
  supplies projection markers, so the hypotheses are inhabited.
  [answer](../formal/FrontierResearch/FiniteMember/Answer.lean#L65)
  refutes the universal assertion at every fixed common arity above one.

## Limits

The probes are closed and may diverge. No requirement that they
themselves be deeds is imposed. There is no decision algorithm here
for arbitrary probes. [C033](../research/claims/C033.md) still supplies
an exact probe outside the pair. The result concerns I and the stated
domains. It neither exhausts Böhm's question nor establishes priority.
