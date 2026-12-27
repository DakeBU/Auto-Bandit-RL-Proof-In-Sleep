#!/usr/bin/env python3
"""Public local text retrieval diagnostic. No model calls or execution of answers."""
import argparse
from hashlib import sha256
import json
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.bench_task_contract import validate
from website.scripts.build_site import scan_module
from website.scripts.proof_paths import MODULES, STEPS

BENCH = ROOT / 'benchmarks/banditrlbench'
CATALOG = BENCH / 'retrieval/catalog.json'
GRAPH = CATALOG.with_name('edges.json')
ACCESS = ('text-retrieval', 'graph-retrieval')
ROLES = ('goal', 'premise')


def digest(data):
    return sha256(data).hexdigest()


def encode(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':')) + '\n').encode()


def current_catalog():
    rows = {}
    for mod in MODULES:
        path = ROOT / 'BanditRLProof' / (mod.replace('.', '/') + '.lean')
        for decl in scan_module(path)['declarations']:
            if decl['kind'] == 'theorem' and not decl['private'] and not decl['placeholder']:
                rows[decl['full_name']] = decl['statement']
    return rows


def load(access=ACCESS[0]):
    if access not in ACCESS:
        raise ValueError('Unknown retrieval profile')
    catalog = json.loads(CATALOG.read_bytes())
    keys = {step.full_name: key for key, step in STEPS.items()}
    prompts, answers, families = {}, {}, {}
    for entry in sorted((BENCH / 'tasks').glob('BRB-FIND-*/task.json')):
        root = entry.parent
        task = validate(root)
        tid = root.name
        env = json.loads((root / 'environment/manifest.json').read_bytes())
        if (task['id'] != tid or task['access'] != 'text-retrieval' or
                env['catalog_sha256'] != digest(CATALOG.read_bytes()) or
                env['access_profiles'] != {ACCESS[0]: None, ACCESS[1]: digest(GRAPH.read_bytes())}):
            raise ValueError('Mismatched package or catalog: ' + tid)
        text = (root / 'instruction.md').read_text(encoding='utf-8').strip()
        title, goal, premise = text.split('\n\n')
        prompts[tid] = dict(id=tid, access=access, contract_sha256=task['contract_sha256'],
                            title=title, goal=goal, premise=premise, budgets=task['budgets'])
        answer = json.loads((root / 'solution/reference.txt').read_bytes())
        if (not all(answer[role] in catalog for role in ROLES) or
                keys[answer['premise']] not in STEPS[keys[answer['goal']]].uses or
                answer['near_miss'] not in catalog or answer['near_miss'] in (answer['goal'], answer['premise'])):
            raise ValueError('Invalid selected goal or direct premise: ' + tid)
        answers[tid] = answer
        families[tid] = task['family']
    if not prompts:
        raise ValueError('No retrieval tasks')
    return catalog, prompts, answers, families


def template(prompt):
    return dict(id=prompt['id'], access=prompt['access'], contract_sha256=prompt['contract_sha256'], goal=[], premise=[])


def lines(records):
    return b''.join(encode(item) for item in records)


def prepare(output, catalog, prompts):
    output.mkdir(parents=True, exist_ok=False)
    (output / 'catalog.json').write_bytes(encode(catalog))
    if next(iter(prompts.values()))['access'] == ACCESS[1]:
        (output / GRAPH.name).write_bytes(GRAPH.read_bytes())
    (output / 'prompts.jsonl').write_bytes(lines(prompts.values()))
    (output / 'responses.jsonl').write_bytes(lines(map(template, prompts.values())))


def terms(text):
    split = re.sub(r'([a-z])([A-Z])', r'\1 \2', text)
    return set(re.findall(r'[a-z]{3,}', split.lower())) - {
        'and', 'the', 'with', 'for', 'that', 'this', 'from', 'which', 'find', 'one', 'its', 'each', 'are'}


def baseline(catalog, prompts, graph=None):
    """A lexical ranking and an optional constraint on catalog proof-value pairs."""
    docs = {name: terms(name + ' ' + sig) for name, sig in catalog.items()}
    for prompt in prompts.values():
        record = template(prompt)
        scores = {}
        for role in ROLES:
            query = terms(prompt[role])
            def overlap(name):
                doc = docs[name]
                return len(query & doc) / math.sqrt(max(1, len(query) * len(doc)))
            scores[role] = {name: overlap(name) for name in docs}
            record[role] = sorted(docs, key=lambda name: (-scores[role][name], name))[:3]
        if graph is not None:
            pairs = sorted((-(scores['goal'][g] + scores['premise'][p]), g, p)
                           for g in docs for p in graph[g])
            for j, role in enumerate(ROLES, start=1):
                record[role] = list(dict.fromkeys(pair[j] for pair in pairs))[:3]
        yield record


def strict_object(pairs):
    if len(dict(pairs)) != len(pairs):
        raise ValueError('Duplicate object field')
    return dict(pairs)


def score(raw, catalog, prompts, answers, families):
    rows = {}
    access = next(iter(prompts.values()))['access']
    for line in raw.decode('utf-8').splitlines():
        row = json.loads(line, object_pairs_hook=strict_object)
        if not isinstance(row, dict) or set(row) != {'id', 'access', 'contract_sha256', *ROLES} or row['access'] != access:
            raise ValueError('Unexpected prediction shape')
        tid = row['id']
        if not isinstance(tid, str) or tid not in prompts or tid in rows:
            raise ValueError('Unknown or repeated task')
        if row['contract_sha256'] != prompts[tid]['contract_sha256']:
            raise ValueError('Stale task contract: ' + tid)
        ranks = {}
        for role in ROLES:
            choices = row[role]
            if (not isinstance(choices, list) or len(choices) > 3 or
                    any(not isinstance(a, str) or a not in catalog for a in choices) or
                    len(set(choices)) != len(choices)):
                raise ValueError('Expected up to three distinct catalog names per role: ' + tid)
            target = answers[tid][role]
            ranks[role] = choices.index(target) + 1 if target in choices else 0
        rows[tid] = ranks
    if set(rows) != set(prompts):
        raise ValueError('Every task must appear exactly once. Use empty lists to abstain.')

    def metrics(ids):
        n = len(ids)
        pair = sum(all(rows[i][r] == 1 for r in ROLES) for i in ids)
        out = dict(count=n, pair_top1_count=pair, pair_top1=pair/n)
        for role in ROLES:
            ranks = [rows[i][role] for i in ids]
            out[role] = dict(top1=ranks.count(1)/n, hit_at_3=sum(bool(r) for r in ranks)/n,
                             mrr_at_3=sum(1/r for r in ranks if r)/n)
        return out

    groups = {f: metrics([i for i in prompts if families[i] == f]) for f in sorted(set(families.values()))}
    return dict(scope='public-dev-draft/' + access, overall=metrics(prompts), by_family=groups,
                graph_sha256=digest(GRAPH.read_bytes()) if access == ACCESS[1] else None,
                family_macro_pair_top1=sum(g['pair_top1'] for g in groups.values())/len(groups),
                ranks=rows, predictions_sha256=digest(raw), catalog_sha256=digest(encode(catalog)),
                prompts_sha256=digest(lines(prompts.values())), scorer_sha256=digest(Path(__file__).read_bytes()))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    cmds = p.add_subparsers(dest='command', required=True)
    for action in ('prepare', 'baseline', 'score'):
        cmd = cmds.add_parser(action)
        cmd.add_argument('path', type=Path)
        cmd.add_argument('--access', choices=ACCESS, default=ACCESS[0])
        if action == 'score':
            cmd.add_argument('--system', required=True, help='Label for the model, agent or baseline under test')
    args = p.parse_args()
    catalog, prompts, answers, families = load(args.access)
    if args.command == 'prepare':
        prepare(args.path, catalog, prompts)
    elif args.command == 'baseline':
        args.path.parent.mkdir(parents=True, exist_ok=True)
        with args.path.open('xb') as out:
            graph = json.loads(GRAPH.read_bytes()) if args.access == ACCESS[1] else None
            out.write(lines(baseline(catalog, prompts, graph)))
    else:
        report = score(args.path.read_bytes(), catalog, prompts, answers, families)
        print(json.dumps(dict(system=args.system, **report), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
