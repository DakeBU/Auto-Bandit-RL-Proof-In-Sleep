#!/usr/bin/env python3
"""Disposable agent steps and fresh, separate Lean checks for a public dev task."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import uuid

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.bench_task_contract import validate, sha
from website.scripts.build_site import scan_module

TASK = ROOT / 'benchmarks/banditrlbench/tasks/BRB-AGENT-OPT-001'
IMAGE = 'python@sha256:139b4d7d7a59d354cc889099e972f4b3e1652b71ee03209024e74c76660d8ac7'
WORKER = ROOT / 'tools/bench_worker.py'
MODULE = ROOT / 'BanditRLProof/Algorithms/UCB.lean'
HEADER = 'import BanditRLProof.Algorithms.UCB\nimport Lean.Util.FoldConsts\nopen BanditRLProof.UCB\n'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def command(*args):
    return subprocess.check_output(list(args), cwd=ROOT, text=True, timeout=120).strip()


def digest(path):
    return sha(path.read_bytes().replace(b'\r\n', b'\n'))


def package():
    task = validate(TASK)
    env = json.loads((TASK/'environment/manifest.json').read_bytes())
    target = TASK/'environment/workspace/statement.txt'
    if (digest(target) != env['statement_sha256'] or digest(MODULE) != env['module_sha256']
            or digest(ROOT/'lake-manifest.json') != env['dependency_lock_sha256']
            or (ROOT/'lean-toolchain').read_text().strip() != env['toolchain'] or IMAGE != env['image']):
        raise ValueError('The task environment differs from its pinned inputs.')
    return task, target.read_text(encoding='utf-8').strip()


def proof_source(statement, proof):
    # Deliberately small exercise language. Isolation is enforced by the separate runtime.
    if not isinstance(proof, str) or not proof.strip() or len(proof.encode()) > 4096:
        raise ValueError('Empty or oversized proof')
    if not re.fullmatch(r'[A-Za-z0-9_ .()\[\],:←∀∈∑μω≤*=\n]+', proof):
        raise ValueError('Unsupported characters')
    if re.search(r'\b(sorry|admit|axiom|unsafe|example|import|theorem|def|class|section|end|'
                 r'by_cases|native_decide|run_tac|run_elab|initialize|set_option|open|do|where)\b', proof):
        raise ValueError('Forbidden command')
    if any(not re.match(r' *(have|intro|apply|exact|rw|simp|simpa|linarith|norm_num)\b', line)
           for line in proof.splitlines()):
        raise ValueError('Expected one supported tactic per line')
    body = '\n'.join('  ' + line for line in proof.splitlines())
    return HEADER + 'theorem Selected ' + statement + ' := by\n' + body + '''
#print axioms Selected
run_cmd do
  let info ← Lean.getConstInfo `Selected
  let some val := info.value? | throwError "Missing proof"
  let names := val.getUsedConstantsAsSet.toList.map (·.toString)
  Lean.logInfo m!"BRB_VALUE {(Lean.toJson names).compress}"
'''


def verdict(code, log):
    if code:
        return dict(accepted=False, reason='lean-error', diagnostic=log[:2000])
    axioms = re.findall(r"^'Selected' depends on axioms: \[([^\]]*)\]", log, re.M)
    names = re.findall(r'^BRB_VALUE (\[.*\])$', log, re.M)
    if len(axioms) != 1 or len(names) != 1 or 'warning:' in log:
        return dict(accepted=False, reason='missing-or-ambiguous-receipt', diagnostic=log[:500])
    ax = sorted(a.strip() for a in axioms[0].split(','))
    if set(ax) - ALLOWED:
        return dict(accepted=False, reason='axioms')
    return dict(accepted=True, axioms=ax, proof_constants=sorted(json.loads(names[0])))


def search(query):
    if not isinstance(query, str) or not 1 <= len(query.strip()) <= 128:
        raise ValueError('Invalid query')
    terms = query.lower().split()
    return [dict(name=d['full_name'], statement=d['statement'][:1500])
            for d in scan_module(MODULE)['declarations']
            if not d['private'] and not d['placeholder'] and d['kind'] == 'theorem'
            and all(t in d['name'].lower() for t in terms)][:8]


def mounts():
    prefix = Path(command('lean', '--print-prefix')).resolve()
    deps = [Path(p).resolve() for p in command('lake', 'env', 'printenv', 'LEAN_PATH').split(os.pathsep) if p]
    roots = [(prefix, '/lean')]
    for path in deps:
        if path.is_relative_to(prefix):
            continue
        if not path.is_relative_to(ROOT/'.lake') or path.parts[-4:] != ('.lake', 'build', 'lib', 'lean'):
            raise ValueError('Unexpected Lean dependency path ' + str(path))
        if path.is_dir():
            roots.append((path, '/lib' + str(len(roots)) + '-brb'))
    if not any((p/'BanditRLProof/Algorithms/UCB.olean').is_file() for p, _ in roots[1:]):
        raise ValueError('Build BanditRLProof.Algorithms.UCB before running')
    return roots


def launch(role, worker, files, data, seconds):
    name = 'brb-' + uuid.uuid4().hex
    memory = '4096m' if role == 'lean' else '256m'
    args = ['docker', 'run', '-i', '--name', name, '--rm', '--pull=never',
            '--network=none', '--read-only', '--user=65534:65534', '--cap-drop=ALL',
            '--security-opt=no-new-privileges', '--memory='+memory, '--memory-swap='+memory,
            '--cpus=2', '--pids-limit=128', '--ipc=none', '--cgroupns=private',
            '--tmpfs=/tmp:rw,noexec,nosuid,nodev,size=64m,mode=1777', '--workdir=/tmp']
    for src, dest in [(worker, '/worker.py'), *files]:
        args += ['--mount', f'type=bind,src={src},dst={dest},readonly']
    if role == 'lean':
        args += ['-e', 'LEAN_PATH=' + ':'.join(dest for _, dest in files[1:])]
    args += [IMAGE, 'python', '-I', '-B', '/worker.py', role]
    started = time.monotonic()
    try:
        result = subprocess.run(args, input=data.encode(), stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, timeout=seconds)
        if result.returncode:
            raise RuntimeError(f'{role} container exit {result.returncode}: ' +
                               result.stderr.decode(errors='replace')[-800:])
        report = json.loads(result.stdout)
        report['resources']['outer_seconds'] = time.monotonic() - started
        return report
    finally:
        # Docker client termination alone would leave the container running.
        subprocess.run(['docker', 'rm', '-f', name], capture_output=True, timeout=15)


def action(value):
    if not isinstance(value, dict) or value.get('tool') not in ('search', 'lean', 'submit'):
        raise ValueError('Invalid action')
    keys = {'tool', 'query' if value['tool'] == 'search' else 'proof'}
    if set(value) != keys:
        raise ValueError('Unexpected action fields')
    return value


def verify_controls(run_check, statement):
    reference = (TASK/'solution/reference.txt').read_text(encoding='utf-8').strip()
    controls = json.loads((TASK/'tests/contract.json').read_bytes())['mutations']
    results = {}
    for label, proof in [('reference', reference), *controls.items()]:
        try:
            proof_source(statement, proof)
        except ValueError:
            result = dict(accepted=False, reason='syntax-policy')
        else:
            result = run_check(proof)
        if result['accepted'] != (label == 'reference'):
            raise RuntimeError('Unexpected control outcome ' + label)
        if label in ('wrong-answer', 'near-miss') and result.get('reason') != 'lean-error':
            raise RuntimeError('Negative control never reached Lean')
        results[label] = result
    return results


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--agent', required=True, type=Path, help='One stateless Python action adapter')
    p.add_argument('--output', required=True, type=Path)
    p.add_argument('--controls', action='store_true')
    args = p.parse_args()
    if sys.platform != 'linux' or not Path('/sys/fs/cgroup/cgroup.controllers').exists():
        sys.exit('Requires Docker on Linux with cgroup v2. No local fallback.')
    task, statement = package()
    commit = command('git', 'rev-parse', 'HEAD')
    if command('git', 'status', '--porcelain', '--untracked-files=no'):
        sys.exit('Run in a clean checkout')
    command('docker', 'image', 'inspect', IMAGE)
    libs = mounts()
    args.output.mkdir(exist_ok=False, parents=True)
    limits = task['budgets']
    start = time.monotonic()
    trace = []
    meta = dict(task=task['id'], contract=task['contract_sha256'], commit=commit,
                image=IMAGE, toolchain=command('lean', '--version'), agent_sha256=sha(args.agent.read_bytes()),
                statement_sha256=sha(statement.encode()), worker_sha256=digest(WORKER),
                controller_sha256=digest(Path(__file__)), limits=limits, status='incomplete',
                token_usage=None, scope='public-dev-isolation-probe', trajectory=trace)
    report = args.output/'receipt.json'

    def save():
        meta['elapsed_seconds'] = time.monotonic() - start
        report.write_text(json.dumps(meta, indent=2, ensure_ascii=False)+'\n', encoding='utf-8')

    def remaining(cap):
        left = limits['wall_seconds'] - (time.monotonic() - start)
        if left <= 0:
            raise TimeoutError('Total wall time exceeded')
        return min(cap, left)

    with tempfile.TemporaryDirectory() as folder:
        worker = Path(folder)/'worker.py'
        agent = Path(folder)/'agent.py'
        for src, dest in [(WORKER, worker), (args.agent, agent)]:
            dest.write_bytes(src.read_bytes())
            dest.chmod(0o444)

        def check(proof):
            source = proof_source(statement, proof)
            reply = launch('lean', worker, libs, source, remaining(110))
            return dict(**verdict(reply['exit_code'], reply['output']), resources=reply['resources'],
                        boundary=reply['boundary'], source_sha256=sha(source.encode()))

        try:
            save()
            if args.controls:
                meta['controls'] = verify_controls(check, statement)
                timeout_agent = Path(folder)/'timeout.py'
                timeout_agent.write_text('import time\ntime.sleep(60)\n')
                timeout_agent.chmod(0o444)
                try:
                    launch('agent', worker, [(timeout_agent, '/agent.py')], '{}', remaining(4))
                except subprocess.TimeoutExpired:
                    meta['timeout_control'] = 'terminated'
                else:
                    raise RuntimeError('Timeout control unexpectedly completed')
                save()
            public = dict(instruction=(TASK/'instruction.md').read_text(), statement=statement,
                          imports=HEADER, history=[])
            meta['prompt_sha256'] = sha(json.dumps(public, sort_keys=True).encode())
            for step in range(limits['tool_calls']):
                reply = launch('agent', worker, [(agent, '/agent.py')], json.dumps(public), remaining(25))
                if reply['exit_code'] or len(reply['output'].encode()) > 8192:
                    raise RuntimeError('Agent failed or exceeded the action size cap')
                req = action(json.loads(reply['output']))
                row = dict(step=step, request=req, agent_resources=reply['resources'], boundary=reply['boundary'])
                trace.append(row)
                save()
                if req['tool'] == 'search':
                    result = dict(matches=search(req['query']))
                else:
                    result = check(req['proof'])
                row['result'] = result
                save()
                if req['tool'] == 'submit':
                    meta['status'] = 'accepted' if result['accepted'] else 'rejected'
                    break
                public['history'].append(dict(request=req, result={k: v for k, v in result.items()
                                            if k in ('accepted', 'diagnostic', 'matches', 'reason')}))
            else:
                meta['status'] = 'budget-exhausted'
        finally:
            save()
    print(json.dumps(dict(status=meta['status'], actions=[r['request']['tool'] for r in trace],
                          receipt_sha256=sha(report.read_bytes()))))
    if meta['status'] != 'accepted':
        sys.exit(1)


if __name__ == '__main__':
    main()
