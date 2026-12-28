"""Display the public integration probe. Never read a private split during site build."""
from html import escape
import json


def render(bench, repo):
    run = json.loads((bench/'agent/first-replay.json').read_bytes())
    search, attempt, final = run['trajectory']
    folder = repo + '/blob/main/benchmarks/banditrlbench'
    cards = []
    for i, (row, heading, description) in enumerate((
        (search, 'Find a lemma', 'Search theorem signatures for a two-radius bound.'),
        (attempt, 'Read the error', 'A one-round event cannot take the whole horizon as input.'),
        (final, 'Repair and submit', 'Use the simultaneous event, then sum over the rounds.'),
    ), 1):
        request, result = row['request'], row['result']
        if i == 1:
            stats = f"{len(result['matches'])} matches"
            label = 'Search results'
            evidence = request['query'] + '\n\n' + '\n\n'.join(m['statement'] for m in result['matches'])
        else:
            usage = result['resources']
            stats = (f"Lean {usage['wall_seconds']:.2f} s · {usage['peak_bytes']/2**20:.0f} MiB peak")
            label = 'Failed attempt' if i == 2 else 'Accepted proof'
            evidence = request['proof'] + '\n\n' + (result['diagnostic'] if i == 2 else
                         'Axioms\n' + '\n'.join(result['axioms']) + '\n\nProof references\n' +
                         '\n'.join(result['proof_constants']))
        cards.append(f'''<article class="replay-step">
<span class="eyebrow">0{i} · {escape(request['tool'])}</span>
<h2>{heading}</h2><p>{description}</p><small>{stats}</small>
<details><summary>{label}</summary><pre tabindex="0"><code>{escape(evidence)}</code></pre></details>
</article>''')
    return f'''<p class="bench-edition">Public UCB exercise · Scripted integration test · No model score</p>
<div class="bench-paths">{''.join(cards)}</div>
<nav class="bench-actions" aria-label="Replay evidence">
<a class="button primary" href="../../proof-finder/index.html#ucb-gap">Why two radii?</a>
<a class="button" href="{folder}/tasks/{run['task']}/instruction.md">Read the task</a>
<a class="button" href="{folder}/AGENTIC.md">Run the probe</a></nav>
<details class="reader-depth"><summary>What was isolated and measured?</summary>
<p>Each action ran offline in a fresh Linux container. Each compilation used a different container with a fixed target and read-only library. The agent received signatures and feedback through a controller. It had no project checkout.</p>
<p>{len(run['trajectory'])} of {run['limits']['tool_calls']} actions · {run['elapsed_seconds']:.2f} s including controls · {run['limits']['wall_seconds']} s limit.
The times on the cards cover compiler workers. The receipt also records CPU time and container peak memory. No tokens were measured.</p>
<p><a href="{folder}/agent/first-replay.json">Full trace and negative controls</a> · <a href="{repo}/actions/runs/52290695989">Original run</a></p></details>
<details class="reader-depth"><summary>Can the factor of two be reduced?</summary>
<p>Take a single round. The comparator has mean and estimate 1 with radius 0.
The selected arm has mean 0 and estimate ½ with radius ½. The scores tie at 1.
Both bands cover their means, but the gap is twice the selected radius.</p>
<p>This is a deterministic comparison. It supplies no probability for the bands.
Two AI reviewers checked the statement and its scope. Independent human review is pending.</p>
<a href="{folder}/agent/REVIEW.md">Read the review and leakage policy</a></details>'''
