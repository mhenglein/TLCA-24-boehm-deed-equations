# Reproduction protocol

Reproduction has three separate scopes: infrastructure, research experiments,
and optional formal checking. Report them separately in the receipt. A healthy
process exit is not enough to call a scientific result reproduced.

## TLCA 24

Use a unique, unused output path below. Install Lean 4.33.1 and Python 3.11+ independently. The [proof check](../formal/README.md) has no third-party Lean dependencies. The experiment suite is empty. The receipt field `formal` reports the audit and fresh kernel replay separately from the infrastructure label.

Build the PDFs with Tectonic 0.17.0 and inspect them with Poppler. The first paper links to proof commit cde8b2776b641c4f3be86b4c99d736b962d37470. The second links to a54a69e6c98a06e9f63e63c650e50d146048124f. The follow-up has four main pages and two appendix pages. A rebuild can differ in metadata.

```sh
tectonic paper/deeds.tex --outdir output/pdf
pdfinfo -url output/pdf/deeds.pdf
pdftotext -layout output/pdf/deeds.pdf -
tectonic paper/whole-relation.tex --outdir output/pdf
pdfinfo -url output/pdf/whole-relation.pdf
pdftotext -layout output/pdf/whole-relation.pdf -
```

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
