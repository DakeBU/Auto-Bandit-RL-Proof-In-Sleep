#!/usr/bin/env python3
"""Check selected reader edges in proof values, then audit each axiom closure."""
import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from website.scripts.proof_paths import READER_MODULES, STEPS
from tools.bench_retrieval import GRAPH, CATALOG, encode

CATALOG_NAMES = sorted(json.loads(CATALOG.read_bytes()))
PROBE_NAMES = sorted(set(CATALOG_NAMES) | {step.full_name for step in STEPS.values()})


def probe():
    lines = ['import BanditRLProof.' + m for m in READER_MODULES] + ['import Lean.Util.FoldConsts']
    for key, name in enumerate(PROBE_NAMES):
        lines.append(f'''#print axioms {name}
run_cmd do
  let info ← Lean.getConstInfo `{name}
  let some value := info.value? | throwError "Missing proof value"
  let names := value.getUsedConstantsAsSet.toList.map (·.toString)
  Lean.logInfo m!"PROOF_PATH {key} {{(Lean.toJson names).compress}}"''')
    return '\n'.join(lines) + '\n'


def check(log):
    rows = {}
    for key, name in enumerate(PROBE_NAMES):
        decl = re.escape("'" + name + "'")
        hits = re.findall(decl + r' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)', log)
        refs = re.findall(r'PROOF_PATH ' + str(key) + r' (\[.*\])', log)
        if len(hits) != 1 or len(refs) != 1:
            raise ValueError(f'Missing or duplicate Lean receipt for {key}')
        axioms = sorted(a.strip() for a in hits[0].split(',') if a.strip())
        if set(axioms) - {'propext', 'Classical.choice', 'Quot.sound'}:
            raise ValueError(f'Unexpected axioms in {key}: {axioms}')
        names = set(json.loads(refs[0]))
        rows[name] = dict(direct=sorted(names.intersection(PROBE_NAMES)), axioms=axioms)
    for key, step in STEPS.items():
        missing = {STEPS[p].full_name for p in step.uses} - set(rows[step.full_name]['direct'])
        if missing:
            raise ValueError(f'{key} has no direct proof-value reference to {sorted(missing)}')
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean', action='store_true', help='Use lean on a prepared LEAN_PATH instead of lake env lean')
    p.add_argument('--report', type=Path)
    p.add_argument('--export', type=Path, help='Write a fresh catalog graph for review without replacing a lock')
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / 'ProofPaths.lean'
        src.write_text(probe(), encoding='utf-8')
        command = ['lean'] if args.lean else ['lake', 'env', 'lean']
        run = subprocess.run(command + [str(src)], cwd=ROOT, capture_output=True, encoding='utf-8')
        if run.returncode:
            sys.exit(run.stdout + run.stderr)
        rows = check(run.stdout)
    graph = {n: sorted(set(rows[n]['direct']).intersection(CATALOG_NAMES)) for n in CATALOG_NAMES}
    if args.export:
        with args.export.open('xb') as out:
            out.write(encode(graph))
    elif graph != json.loads(GRAPH.read_bytes()):
        sys.exit('Catalog graph drift. Recheck the reader and version the affected diagnostic before publishing.')
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(rows, indent=2) + '\n', encoding='utf-8')
    print(f'Checked {len(rows)} axiom closures, {sum(map(len, graph.values()))} catalog references and '
          f'{sum(len(s.uses) for s in STEPS.values())} selected reader edges.')


if __name__ == '__main__':
    main()
