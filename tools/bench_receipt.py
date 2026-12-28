"""Check the public scripted run, never treat it as a model result."""
import json
from pathlib import Path
import sys


def require(value, message):
    if not value:
        raise ValueError(message)


def validate_receipt(r):
    require(r['scope'] == 'public-dev-isolation-probe' and r['task'] == 'BRB-AGENT-OPT-001'
            and r['token_usage'] is None, 'unexpected scope')
    trace = r['trajectory']
    require(len(trace) <= r['limits']['tool_calls'] and 0 < r['elapsed_seconds'] <= r['limits']['wall_seconds'],
            'over budget')
    require([row['step'] for row in trace] == list(range(len(trace))), 'step order')
    for field in ('agent_sha256', 'statement_sha256', 'contract', 'prompt_sha256', 'worker_sha256', 'controller_sha256'):
        require(len(r[field]) == 64 and int(r[field], 16) >= 0, 'missing provenance')
    require(r['status'] == 'accepted' and r['timeout_control'] == 'terminated', 'incomplete run')
    require([a['request']['tool'] for a in trace] == ['search', 'lean', 'submit'], 'incomplete trace')
    require(trace[0]['result']['matches'], 'empty search')
    require(trace[1]['result']['reason'] == 'lean-error' and not trace[1]['result']['accepted'], 'missing negative')
    require(trace[1]['request']['proof'] != trace[2]['request']['proof'], 'no repair')
    require(trace[2]['result']['accepted'], 'final Lean check')
    require('BanditRLProof.UCB.meanGap_le_two_radius_of_not_finiteHorizonConfidenceBadEvent'
            in trace[2]['result']['proof_constants'], 'expected dependency absent')
    controls = r['controls']
    require(set(controls) == {'reference','wrong-answer','near-miss','no-op','placeholder',
                              'import','statement','axiom','spoof','verifier-tamper'}, 'missing controls')
    for key, result in controls.items():
        require(result['accepted'] == (key == 'reference'), key)
    checks = [x['result'] for x in trace[1:]] + [controls[k] for k in ('reference','near-miss','wrong-answer')]
    for row in checks:
        require(len(row['source_sha256']) == 64, 'missing source hash')
        if row['accepted']:
            require(set(row['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}, 'unexpected axiom')
        else:
            require(row['reason'] == 'lean-error' and row['diagnostic'], 'negative skipped Lean')
    for row in checks + trace:
        boundary = row['boundary']
        require(set(boundary) == {'nonroot','network','read_only','dropped_caps','no_new_privileges',
                                  'seccomp','pids','memory','cpu','tmpfs','no_host','separate_roles'}
                and all(boundary.values()), 'isolation')
        stats = row.get('resources', row.get('agent_resources'))
        require(all(stats[k] > 0 for k in ('wall_seconds','cpu_usec','peak_bytes','outer_seconds')), 'resource gap')
    print('Checked public replay, 3 agent steps, 5 compiler runs, negative controls, time limit and resource records.')


if __name__ == '__main__':
    validate_receipt(json.loads(Path(sys.argv[1]).read_bytes()))
