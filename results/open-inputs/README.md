# Checks for fixed free inputs

13 December 2026 · [issue 61](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/61)
· [claims and proofs](../../notes/open-inputs.md)

## Historical handoff

The scoped checks passed at [0fe6d04](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/0fe6d04a5cbff9a0e1f5475a7840f6cd6981783c).
The branch by itself failed the shared import and audit checks. The
integration includes the five modules and all 29 entries, registers
[E001](../../experiments/records/E001.md) and preserves the original
receipts below. For the current checkout use the [joint verification](../README.md#two-variants).
The commands below describe the earlier branch.

## Lean

[Lean inventory](lean.json) pins base 5f3685c, proof commit b2b6262,
five source hashes, Lean 4.33.1 and all 29 added theorem axiom sets.
No proof file changed after that commit. Use a clean checkout in a
separate build directory. The runs used low process priority with
`LEAN_NUM_THREADS` set to 1 or 2.

```sh
cd formal
export LEAN_NUM_THREADS=2
nice -n 12 lake build FrontierResearch.OpenInputs.Hidden FrontierResearch
nice -n 12 lake env leanchecker --fresh FrontierResearch.OpenInputs.Hidden
```

Both commands passed in a clean clone. The build produced no warnings.
The fresh replay targets the new module that imports the other four.
The checked quantifiers and uses are listed in the [note](../../notes/open-inputs.md#evidence-and-limits).
Separate scratch examples instantiated the main implication for the
three stated classes and arbitrary positive context size. They passed
with warnings treated as errors.

To inspect the union of the two import graphs without editing the
aggregate, add the second import to the audit command on stdin.

```sh
sed '/^import FrontierResearch$/a\
import FrontierResearch.OpenInputs.Hidden
' AxiomAudit.lean | lake env lean --stdin
```

The source-located report covered all 77 modules. The 877 existing
entries matched the names and exact axiom sets in the base inventory.
The remaining 29 matched the `OpenInputs` namespace. Each used a subset
of `propext`, `Classical.choice` and `Quot.sound`. The report found
no project axiom.

A separate standalone check used the repository's `verify` on the
base assembly followed by the five files in dependency order, removing
their import lines. Elaboration with warnings as errors and fresh kernel
replay passed. The 10,584-line source had SHA-256
`d3df16790ad9d7793156dc079c5d53d61e2d444b8a9af73b3c3ee8231157e477`.
This is a local assembly check. It differs from the repository command
that requires all sources reachable from one aggregate.

Run from the repository root with the base commit available.

```sh
export LEAN_NUM_THREADS=1
nice -n 12 python3.12 - <<'PY'
import hashlib, subprocess, tempfile
from pathlib import Path
from scripts.standalone import assemble, verify
base = '5f3685caf0eafdeeb69acc7a7ad3b2d7fcbc46e7'
with tempfile.TemporaryDirectory() as tmp:
    data = subprocess.check_output(['git', 'archive', base, 'formal'])
    subprocess.run(['tar', '-x', '-C', tmp], input=data, check=True)
    src = assemble(Path(tmp) / 'formal')
for name in ('Relative', 'Guard', 'Fresh', 'Classification', 'Hidden'):
    path = Path('formal/FrontierResearch/OpenInputs', name + '.lean')
    lines = path.read_text().splitlines()
    src += f'\n-- FrontierResearch.OpenInputs.{name}\n'
    src += '\n'.join(x for x in lines if not x.startswith('import ')).strip() + '\n'
print(len(src.splitlines()), hashlib.sha256(src.encode()).hexdigest())
verify(src)
PY
```

## Direct controls

[Fixture receipt](fixtures.json) pins the runner, clean source revision
4d18cd2 and both limits. With Python 3.12.5, from the repository root,

```sh
python3.12 experiments/open-inputs/check.py
python3.12 experiments/open-inputs/check.py --limit 0
```

- **PASS** at 80 contractions per side in each comparison. All 91
  positive and 165 negative fixtures matched.
- **UNKNOWN** at zero contractions. The cutoff control left 240
  comparisons unresolved. The other 16 needed no search. No negative
  answer follows from exhausting the bound.

The [runner](../../experiments/open-inputs/check.py) uses names,
capture-avoiding substitution and leftmost outermost reduction under
binders. It tests equality on a common reduct modulo alpha. It reports
inequality only after both sides reach distinct normal forms. The
unequal-length self-application fixture prepares an explicit common
reduct by unfolding the shorter side once per missing binder before
the bounded comparison. There is no randomness or external package.

Cases include capture, eta exclusion, marker order, both zero-mixed
orders, the diagonal versus gap collision, an instance changing a free
head, reversed indexed equations, positive unequal lengths through
three, fresh versus repeated names, and a fixed-probe reduction.
The finite guard control uses identity versus eta expansion on lambda
arguments. It also tests the disagreement on a variable. Those programs
do not supply C006. The general proof uses the stream checked in Lean.

The first name-collision fixture accidentally used λxy.a y, which
has an eta redex at the prefix. The whole-input syntax check rejected it.
Appending I to both sides repaired the fixture. Early Lean builds also
caught an import omission, shift and rewrite errors. The final clean
proof build includes the repairs.

## Repository gates and handoff

The unmodified repository scripts gave these results.

- `python3.12 scripts/check_paper.py --pinned` passed for all 165
  existing targets. The paper is outside this branch's scope.
- `python3.12 scripts/check_formal.py` on b2b6262 failed at module
  coverage. It listed exactly the five modules in [lean.json](lean.json).
- `python3.12 scripts/check.py --experiments` and the clean-clone
  `python3.12 scripts/reproduce.py --output <new-directory>` on
  1955352 failed only at `test_standalone_import_graph` with those same
  five unreachable modules. The other 40 tests passed. The manifest
  experiment step was not run. The scoped runner above was run directly.

To integrate, the lead needs to import `FrontierResearch.OpenInputs.Hidden`
from the shared aggregate, audit the additional declarations and register
the records and checks they accept. Then run the combined checks and
clean reproduction. The zero-limit diagnostic is intentionally inconclusive.
Do not register it as a passing acceptance test.
