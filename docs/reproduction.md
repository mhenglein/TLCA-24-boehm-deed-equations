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

The first command after creating the temporary directory clones the committed revision, hashes tracked files, checks the ledger, tests the tooling, builds the Lean modules, checks the exact inventory and replays the kernel. See `receipt.json` and `formal.log` inside the output directory. The experiment suite is empty, so its status is NOT_RUN and the aggregate label is INFRASTRUCTURE_ONLY. Check the separate `formal`, `infrastructure` and `gate` fields. The standalone check uses a separate temporary directory and replays the single compiled file. A release includes that source and its SHA-256 digest.

## Review copy

The [modular proof](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/01489fcff28e0498504b249b218a08f0d5cc3cc8) is the pin in the paper. Check the matching theorem names and source lines with the command below. The [current guide](../formal/README.md) maps the main results to declarations. For independent reading, start from [the problem](https://tlca.di.unito.it/opltlca/problem24.pdf) and the [manuscript](../output/pdf/tlca24.pdf) before consulting the formalization.

## Rebuild the paper

Install Tectonic and Poppler. Use a full clone containing the proof revision in the `\lean` macro of [the LaTeX source](../paper/tlca24.tex). The first Tectonic run can fetch missing TeX resources.

```sh
python3 scripts/check_paper.py --pinned --rebuild
```

This checks the names and lines in the source, compares each linked module with the cited revision, rebuilds in a temporary directory, and compares extracted text and PDF link targets. It ignores PDF metadata. A shallow checkout can omit `--pinned`. With no flags the check only needs Python. To inspect the pages run `pdftoppm -scale-to 1200 -png output/pdf/tlca24.pdf "$out/page"`. Release verification used Tectonic 0.17.0 and Poppler (pdftotext 26.06.0).

The earlier papers on deeds ([LaTeX](../paper/deeds.tex), [PDF](../output/pdf/deeds.pdf)) and the whole relation ([LaTeX](../paper/whole-relation.tex), [PDF](../output/pdf/whole-relation.pdf)) retain their own proof commits. They are historical records. [The unified paper](../paper/tlca24.tex) supersedes them for the current results.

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
