# Reproduction protocol

Reproduction separates infrastructure checks, research experiments and proof verification. Report them separately in the receipt. A healthy
process exit is not enough to call a scientific result reproduced.

## TLCA 24

The main check needs Python 3.11+ and Lean 4.33.1 with Lake. The [Lean guide](../formal/README.md) explains the statements, zero package dependencies and audit. From a clean Git checkout, give the runner a new, empty destination name outside the source tree.

```sh
out=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-24-replay.XXXXXX")
python3 scripts/reproduce.py --formal --output "$out/check"
python3 scripts/standalone.py --check
python3 scripts/standalone.py > "$out/TLCA24.lean"
```

The first command after creating the temporary directory clones the committed revision, hashes tracked files, checks the ledger, tests the tooling, builds the Lean modules, checks the exact inventory and replays the kernel. See `receipt.json` and `formal.log` inside the output directory. The same run checks the [fixed-parameter examples](../experiments/records/E001.md) and [βη examples](../experiments/records/E002.md). Check `research_experiments`, `formal`, `infrastructure` and `gate` separately. A passing example suite says nothing about cases outside those fixtures. The standalone check uses a separate temporary directory and replays the single compiled file. A release includes that source and its SHA-256 digest.

For the [two variants](../reviews/variants.md), the shared inventory covers
both sets of declarations. To repeat the isolated βη check, run
`python3 experiments/beta-eta/verify.py`. It compiles the native module
in a temporary directory, checks its registered axiom sets and replays it.
Use the full check above to detect missing modules or unlisted declarations.

## Review copy

The main article cites [the earlier proof](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/01489fcff28e0498504b249b218a08f0d5cc3cc8), [the extension for Theorem 8](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/2e994c8e27c0b61f9a5f376222bdd8df05e78546) and [the extension for Theorem 9](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/7002256eebedf77916dcdc6ef37d0d2828de2d23). [Theorems 10–13 and the raw translator](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/cba14310bb0332a2fd3d3170bd05ae5618bf9477) use the next revision. [Theorems 14–16](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/5c1a8c373c13e5f6b131061cc10f1ed83555a856) use the previous combined proof. [Adaptive termination, negative certificates and Theorem 17](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/fc9b371feba3b0d355c96eac09f3ac9300aeae6f) use the latest combined proof. Check the matching theorem names and source lines with the command below. The [current guide](../formal/README.md) maps the main results to declarations. For independent reading, start from [the problem](https://tlca.di.unito.it/opltlca/problem24.pdf) and the [manuscript](../output/pdf/tlca24.pdf) before consulting the formalization.

## Rebuild the paper

Download the [standalone LaTeX sources](../output/latex/tlca24-source.zip)
and unzip them. Each manuscript includes its bibliography. There are
no local fonts, style files or figures to fetch. In the extracted
directory, use `tectonic tlca24.tex` for the main paper. The two other
commands are in `BUILD.txt`. The first run may fetch standard TeX packages.

For the complete check, use a full Git clone, Python 3.11 or later,
Tectonic and Poppler. Run this from the repository root.

```sh
python3 scripts/check_paper.py --pinned --rebuild
```

This checks the ZIP against the three editable files, verifies declaration
names and lines at all eight cited commits, and compares the current
paper's cited Lean modules with the checkout. It builds the packaged
sources in a temporary directory, checks the TeX logs and compares the
text, link targets and rendered pages with the published PDFs. Both
copies are rendered with the same Poppler at 900 pixels on the long
edge. PDF creation times may differ. A shallow clone can omit `--pinned` to
skip historical line checks and the comparison against Git objects.

For a paper edit, run `python3 scripts/check_paper.py --pinned --build`
to regenerate all three PDFs and the ZIP after checking them. Render
each PDF with Poppler and inspect every page before integrating. For example,
`pdftoppm -scale-to 1200 -png output/pdf/tlca24.pdf "$out/page"` renders
the main article. This edition used Tectonic 0.17.0 with Poppler
26.11.0 for `pdftoppm` and `pdfinfo`, and 26.06.0 for `pdftotext` and
`pdffonts`. The [current receipt](../results/observations.json) lists the
proof and publication revisions, file digests and checks. The
[earlier edition receipt](../results/typesetting.json) records the
original typesetting review.

The [unified paper](../output/pdf/tlca24.pdf) supersedes two historical
companions. Their updated typography keeps the earlier results, dependencies
and proof revisions.

| Earlier paper | Editable source | Proof revision |
| --- | --- | --- |
| [What can a deed equation tell us?](../output/pdf/deeds.pdf) | [deeds.tex](../paper/deeds.tex) | [cde8b27](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/cde8b2776b641c4f3be86b4c99d736b962d37470) |
| [What all closed solutions can miss](../output/pdf/whole-relation.pdf) | [whole-relation.tex](../paper/whole-relation.tex) | [a54a69e](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/a54a69e6c98a06e9f63e63c650e50d146048124f) |

The current paper and proof correspond to the commit you check out.
[Version 1.1.0](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/releases/tag/v1.1.0)
and [version 1.0.0](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/releases/tag/v1.0.0)
preserve earlier results. Their standalone files and checksums apply only
to those versions. Cite the revision used for a current result.

## Base checks

Use Python 3.11 or newer. Start from a clean, committed checkout and run:

```sh
python3 scripts/check.py
```

The default check validates registry structure, generated navigation, source
paths, and repository tests. It skips registered research experiments with
`NOT_RUN` unless the `--experiments` option is supplied. It does not silently
turn a skipped research run into a pass.

## Experiment manifest

`experiments/manifest.json` is the experiment runner's canonical input:

```json
{
  "version": 1,
  "experiments": [
    {
      "id": "E001",
      "command": ["{python}", "experiments/foo.py"],
      "timeout_seconds": 60,
      "mode": "acceptance"
    }
  ]
}
```

Each entry must have a registered `Exxx` record. `command` is an argument array;
`{python}` resolves to the selected Python executable. `timeout_seconds` is a
positive bound. `mode` is either `acceptance` or `diagnostic`.

The experiment process must finish with one final JSON line on stdout containing
`status` and `summary`:

```json
{"status":"PASS","summary":"all fixtures matched","cases":12}
```

The allowed statuses are `PASS`, `FAIL`, and `UNKNOWN`. A non-zero process exit
is `FAIL`. A bounded timeout is `UNKNOWN` after the runner terminates the child.
For `acceptance`, every experiment must return `PASS`. For `diagnostic`, an
`UNKNOWN` result is recorded as `INCONCLUSIVE`; it never produces an overall
`PASS`. Any `FAIL` fails the experiment gate.

Run registered experiments into a new, empty output directory:

```sh
python3 scripts/experiments.py --output work/experiment-run
```

The runner writes stdout/stderr logs and a summary receipt containing each experiment's result. Keep these
outputs linked from the corresponding `Exxx` record; do not edit receipts by
hand.

## Fresh-clone reproduction

To reproduce the exact local `HEAD`, with no uncommitted changes:

```sh
python3 scripts/reproduce.py --output /tmp/TLCA-24-reproduction-UNIQUE
```

Reproduction always runs the registered manifest. Add `--formal` to also run
the pinned formal job:

```sh
python3 scripts/reproduce.py \
  --output /tmp/TLCA-24-reproduction-UNIQUE \
  --formal
```

The receipt records the source revision, infrastructure checks, research
experiment results, formal result, commands, limits, and any unavailable scope.
Do not label the entire project reproduced when only infrastructure passed.

`gate` reports whether the required checks satisfied their contracts. The
separate `status` is `INFRASTRUCTURE_ONLY` for an empty research suite and
`INCONCLUSIVE` when diagnostic experiments return `UNKNOWN`. Such a diagnostic
run can exit zero because it ran correctly; inspect its receipt before using
the result. Acceptance experiments returning `UNKNOWN` fail the gate. An
experiment's own `PASS` means only that its stated, bounded checks passed.

Reproduction needs Git and a clean committed checkout. Its output directory
must be new and outside that checkout. Python and optional Lean must already be
installed; the runner does not reproduce the operating system or install tools.
On Linux and macOS, timeouts kill the experiment process group. On Windows,
only the directly launched process is terminated, so avoid spawned child jobs.

Only manifest entries are executed. The receipt lists registered experiment
IDs omitted from the manifest under `not_scheduled`, including historical runs.
Review that coverage before describing a whole research result as reproduced.
