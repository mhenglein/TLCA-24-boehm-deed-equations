# TLCA 24 · Results and open question

[Paper](output/pdf/tlca24.pdf) · [Lean](formal/README.md) · [Original problem](research/problem.md) · [Index](research/INDEX.md) · [Reviews](reviews/release.md) · [Evidence](results/README.md)

## What is proved

Use closed beta normal inputs of fixed common positive arity, a shared list of distinct closed beta-eta normal markers and beta conversion. An answer gives the truth value of one encoded equation at a test term. The tests are chosen independently of the inputs.

- [C008](research/claims/C008.md) compresses the generic test to one free occurrence. [C009](research/claims/C009.md) needs one fixed closed test for two normalizing residuals or two tests if just one is known to normalize. [C010](research/claims/C010.md) proves the two-test bound is sharp in the worst case above arity one. The general positive results use a supplied decoder. The [finite separation theorem](sources/README.md) supplies it in mathematics. Lean checks projection markers directly.
- [Q001](research/questions/Q001.md) is settled. [C005](research/claims/C005.md) proves that all closed answers determine the original solution set exactly at arity one. [C011](research/claims/C011.md) hides the packed solutions of an arbitrary equation against the empty set at every higher arity, using every prefix binder. The common encoded set may depend on that equation. [C006](research/claims/C006.md) and [C007](research/claims/C007.md) supply the closed witness and its enumeration internally.
- [C001](research/claims/C001.md) gives the generic criterion. [C002](research/claims/C002.md) concerns the code itself, including normalization, injectivity and arity limitations. [C003](research/claims/C003.md) and [C004](research/claims/C004.md) use proof lengths. The earlier normal-form size bound is redundant by C009.

## What remains open here

[Q002](research/questions/Q002.md) and [issue 16](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/16) ask about eta-free original inputs. [C013](research/claims/C013.md) rules out reasoning from every closed test at just one first entry. [C012](research/claims/C012.md) prevents replacing the two right sides in C011 by distinct eta-free bodies that agree at all abstraction tuples. Both equations can fail at a separating tuple. The next task is to force one true and the other false by varying the first entry, or find a pair that agrees on all entries but differs before closing. Start at arity two.

Böhm's original sheet is open-ended. These results address the stated interpretation and boundary cases. No claim of a general decision procedure or full resolution of other readings.

## Integration record

[A008](research/approaches/A008.md) is active. Codex TLCA-24-eta-all owns the new proof and integration under [issue 16](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/16#issuecomment-7664694650). The release ledger is [A007](research/approaches/A007.md). [Issue 20](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/20) records the exact integrated revision, hosted checks and release readback. The [decision log](research/PLAN.md) links the intermediate attempts. Earlier milestones are [the first paper](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/5) and [the whole-set classification](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/11).
