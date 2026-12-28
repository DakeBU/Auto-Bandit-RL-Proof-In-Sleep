#!/usr/bin/env python3
"""Screen a private candidate split without exporting its questions, answers or family labels."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from fractions import Fraction
import argparse
import json
import re
import subprocess
import unicodedata
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.bench_task_contract import sha, validate

BASE = ROOT / 'benchmarks/banditrlbench'
# The original QA and the later retrieval views must travel together.
GROUPS = {'expected-regret-accounting': 'regret-accounting',
          'estimator-semantics': 'confidence-schedules',
          'bellman-evaluation-v1': 'finite-horizon-optimality'}


def normalized(text):
    return ' '.join(re.findall(r'\w+', unicodedata.normalize('NFKC', text).casefold()))


def features(text):
    words = normalized(text).split()
    return {tuple(words[i:i+4]) for i in range(len(words)-3)}


def aliases(row):
    canonical = {normalized(k): normalized(v) for k, v in GROUPS.items()}
    return {canonical.get(normalized(v), normalized(v))
            for v in [row['family'], *row['aliases']] if normalized(v)}


def conflicts(x, y):
    reasons = []
    if x['id'] == y['id']:
        reasons.append('duplicate-id')
    if aliases(x) & aliases(y):
        reasons.append('family-or-alias')
    if set(x['anchors']) & set(y['anchors']):
        reasons.append('shared-anchor')
    for k in ('question', 'answer'):
        left, right = features(x[k]), features(y[k])
        if normalized(x[k]) == normalized(y[k]):
            reasons.append('duplicate-'+k)
        elif min(len(left), len(right)) >= 5 and len(left & right) / min(len(left), len(right)) >= 0.50:
            reasons.append('near-'+k)
    return reasons


def packages():
    for c in json.loads((BASE/'cores.json').read_bytes())['cores']:
        yield dict(id=c['core_id'], family=c['family_id'], question=c['question'], answer=c['answer'],
                   aliases=[], anchors=['declaration:' + c['source_declaration']])
    for f in sorted((BASE/'tasks').glob('*/task.json')):
        t = validate(f.parent)
        yield package_row(t, lambda s: (f.parent/s).read_text(encoding='utf-8'))


def package_row(t, read):
    return dict(id=t['id'], family=t['family'], question=read('instruction.md'),
                answer=read('solution/reference.txt'), aliases=t.get('solution_aliases', []),
                anchors=[v['id'] for v in t['graph_anchors']])


def other_packages(rev):
    if not re.fullmatch(r'[a-f0-9]{40}', rev):
        raise ValueError('Expected a frozen Git object')
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=ROOT).decode()
    files = git('ls-tree', '-r', '--name-only', rev, '--', 'benchmarks/banditrlbench/tasks').splitlines()
    tasks = [f for f in files if f.endswith('/task.json')]
    if not tasks:
        raise ValueError('No task packages in additional source')
    for task in tasks:
        def read(s):
            return git('show', rev+':'+task.removesuffix('task.json')+s)
        yield package_row(json.loads(read('task.json')), read)


def rational(pair):
    if (type(pair) is not list or len(pair) != 2 or
            any(type(x) is not int or abs(x) >= 10**40 for x in pair) or pair[1] <= 0):
        raise ValueError('Expected two bounded integers and a positive denominator')
    return Fraction(*pair)


def prompts(rows):
    return [{'id': f'item-{i:04}', 'question': row['question']} for i, row in enumerate(rows, 1)]


def grade(rows, responses):
    # Only a sealed rational component. Expert assessment of the reasoning is separate.
    ids = [item['id'] for item in prompts(rows)]
    if type(responses) is not dict or set(responses) != set(ids):
        raise ValueError('Incomplete submission')
    return sum(rational(responses[k]) == rational(row['expected']) for k, row in zip(ids, rows))


def check_private(rows, public):
    if not rows:
        raise ValueError('Empty holdout')
    for row in rows:
        if (row.get('split') != 'private-candidate' or
                not all(isinstance(row.get(k), str) and normalized(row[k]) for k in
                        ('id', 'question', 'answer', 'family', 'near_miss', 'why_wrong')) or
                not all(isinstance(row.get(k), list) and all(isinstance(v,str) and normalized(v) for v in row[k])
                        for k in ('aliases', 'anchors')) or not row['aliases'] or
                normalized(row['answer']) == normalized(row['near_miss'])):
            raise ValueError('Incomplete private record')
        if rational(row['expected']) == rational(row['foil']):
            raise ValueError('The foil must be mathematically different')
    findings = Counter()
    for secret in rows:
        for known in public:
            findings.update(conflicts(secret, known))
    for a, b in combinations(rows, 2):
        findings.update('internal-'+reason for reason in conflicts(a, b))
    return dict(public_rows=len(public), candidate_rows=len(rows), flags=dict(findings),
                decision='quarantine' if findings else 'human-review-required')


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--private', type=Path, required=True)
    cli.add_argument('--also-commit', action='append', default=[])
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument('--export', type=Path, help='Write private question-only JSON to a new file')
    mode.add_argument('--responses', type=Path, help='Check an exact rational component offline')
    args = cli.parse_args()
    if any(path.resolve().is_relative_to(ROOT) for path in
           (args.private, args.export, args.responses) if path is not None):
        sys.exit('Private material must remain outside this checkout')
    public = list(packages())
    for rev in args.also_commit:
        public.extend(other_packages(rev))
    raw = args.private.read_bytes()
    rows = json.loads(raw)
    result = check_private(rows, public)
    if not result['flags']:
        if args.export:
            with args.export.open('x', encoding='utf-8') as stream:
                json.dump(prompts(rows), stream, ensure_ascii=False)
        if args.responses:
            def unique(pairs):
                if len(dict(pairs)) != len(pairs):
                    raise ValueError('Repeated response ID')
                return dict(pairs)
            responses = json.loads(args.responses.read_bytes(), object_pairs_hook=unique)
            result['component_matches'] = grade(rows, responses)
    result.update(candidate_sha256=sha(raw), additional_snapshots=args.also_commit,
                  public_sha256=sha(json.dumps(public, sort_keys=True).encode()))
    print(json.dumps(result))
    if result['flags']:
        sys.exit(1)


if __name__ == '__main__':
    try:
        main()
    except (ValueError, TypeError, KeyError, AttributeError, OSError, subprocess.SubprocessError):
        sys.exit('Screening failed. Check the private records, response format and paths offline.')
